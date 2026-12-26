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

val declare : AST.ident -> symbol_info -> unit
val reset : unit -> unit

val is_static : AST.ident -> bool
val is_external : AST.ident -> bool
val needs_GOT_access : AST.ident -> bool
val alignof : AST.ident -> int option
val is_aligned : AST.ident -> Camlcoq.Z.t -> bool
val sections : AST.ident -> Sections.section_name list
val is_small_data : AST.ident -> Integers.Ptrofs.int -> bool
val is_rel_data : AST.ident -> 'a -> bool
val inline : AST.ident -> inline_status
val is_iso_inline_definition : AST.ident -> bool
val location : AST.ident -> C.location
val literal : AST.ident -> literal_status
