(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*        Xavier Leroy, Collège de France and INRIA Paris              *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the GNU Lesser General Public License as        *)
(*  published by the Free Software Foundation, either version 2.1 of   *)
(*  the License, or  (at your option) any later version.               *)
(*  This file is also distributed under the terms of the               *)
(*  INRIA Non-Commercial License Agreement.                            *)
(*                                                                     *)
(* *********************************************************************)

open Camlcoq

(** Record useful information about global variables and functions,
  and associate it with the corresponding AST identifiers. *)

type inline_status =
  | No_specifier (* No inline specifier and no noinline attribute *)
  | Noinline     (* The atom is declared with the noinline attribute *)
  | Inline       (* The atom is declared inline *)

type literal_status =
  | No_literal
  | String_literal
  | Wide_string_literal

type symbol_info =
  { storage: C.storage;              (* storage class *)
    defined: bool;                   (* defined in the current comp. unit? *)
    size: int64 option;              (* size in bytes *)
    alignment: int option;           (* alignment *)
    sections: Sections.section_name list; (* in which section to put it *)
      (* 1 section for data, 3 sections (code/lit/jumptbl) for functions *)
    access: Sections.access_mode;    (* access mode, e.g. small data area *)
    inline: inline_status;           (* function declared inline? *)
    literal: literal_status;         (* is this a string literal? *)
    loc: C.location                  (* source location *)
}

let symbol_info : (AST.ident, symbol_info) Hashtbl.t = Hashtbl.create 103

let reset () =
  Hashtbl.clear symbol_info

let declare a i =
  Hashtbl.add symbol_info a i

let is_static a =
  try
    (Hashtbl.find symbol_info a).storage = C.Storage_static
  with Not_found ->
    false

(* Is it possible for symbol [a] to be defined in a DLL?
   Yes, unless [a] is defined in the current compilation unit, or is static.
   (This criterion is appropriate for macOS and for Cygwin; for ELF,
    see [atom_needs_GOT_access] below.)  *)
let is_external a =
  match Hashtbl.find symbol_info a with
  | { defined = true } -> false
  | { storage = C.Storage_static } -> false
  | { storage = C.Storage_default; size = Some _ } -> !Clflags.option_fcommon
  | _ -> true
  | exception Not_found -> true

(* In ELF PIC code, all non-static symbols must be accessed through
   the GOT, even if they are defined in the current compilation unit.
   (This is to allow symbol interposition by the dynamic loader.)
   In ELF PIE code, there is no interposition, so locally-defined
   symbols do not need GOT access.
   In non-PIC, non-PIE mode, the GOT is unused. *)
let needs_GOT_access a =
  if !Clflags.option_fpic then
    not (is_static a)
  else if !Clflags.option_fpie then
    is_external a
  else
    false

let alignof a =
  try
    (Hashtbl.find symbol_info a).alignment
  with Not_found ->
    None

let is_aligned a sz =
  match alignof a with
  | None -> false
  | Some align -> align mod (Z.to_int sz) = 0

let sections a =
  try
    (Hashtbl.find symbol_info a).sections
  with Not_found ->
    []

let is_small_data a ofs  =
  try
    let info = Hashtbl.find symbol_info a in
    info.access = Sections.Access_near
    && (match info.size with
        | None -> false
        | Some sz ->
            let ofs = camlint64_of_ptrofs ofs in 0L <= ofs && ofs < sz)
  with Not_found ->
    false

let is_rel_data a ofs =
  try
    (Hashtbl.find symbol_info a).access = Sections.Access_far
  with Not_found ->
    false

let inline a =
  try
    (Hashtbl.find symbol_info a).inline
  with Not_found ->
    No_specifier

(** Iso C99 defines inline definitions of functions as functions
    with inline specifier and without extern. These functions do
    not provide an external definition. In the case of non static
    functions this means that no code should be generated for these
    functions. *)
let is_iso_inline_definition a =
  try
    let i = Hashtbl.find symbol_info a in
    match i.storage with
    | C.Storage_default -> i.inline = Inline
    | _ -> false
  with Not_found ->
    false

let location a =
  try
    (Hashtbl.find symbol_info a).loc
  with Not_found ->
    Cutil.no_loc

let literal a =
  try
    (Hashtbl.find symbol_info a).literal
  with Not_found ->
    No_literal

