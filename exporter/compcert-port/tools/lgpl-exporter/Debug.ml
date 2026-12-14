(*
   Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
   SPDX-License-Identifier: LGPL-2.1-or-later
   Part of csyntax2sexp-lgpl, the exporter of the release package (exporter/README.md):
   our replacement of a CompCert 3.17 module, written from 2026-11-04 to 2026-12-10 (dates of its history in the
   development repository); it translates no CompCert file. Like every CompCert-related file of this
   package, it is distributed under the GNU Lesser General Public License, version 2.1 or (at your
   option) any later version: exporter/COPYING.LGPL-2.1. It is distributed in the hope that it will be
   useful, but WITHOUT ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS
   FOR A PARTICULAR PURPOSE. See the License for more details.
*)
(* Debug-information stubs for csyntax2sexp-lgpl.

   Our own module (compcertlean).  The LGPL front end (cparser/Elab.ml,
   Cleanup.ml, Unblock.ml, cfrontend/C2C.ml) reports declarations, scopes and
   struct layouts to a `Debug` module so that `ccomp -g` can emit DWARF.
   This exporter produces no debug information (Clflags.option_g is false),
   so every hook does nothing.  The signatures follow the call sites; CompCert's
   own debug/ directory is not used. *)

(* cparser/Elab.ml *)
let insert_global_declaration _env _dec = ()
let insert_local_declaration _sto _id _ty _loc = ()

(* cparser/Cleanup.ml *)
let remove_unused _id = ()
let remove_unused_function _id = ()

(* cparser/Unblock.ml *)
let add_lvar_scope _fun_id _var_id _scope = ()
let enter_function_scope _fun_id _scope = ()
let enter_scope _fun_id _parent _scope = ()

(* cfrontend/C2C.ml *)
let set_member_atom ~str_id:_ _name ~fld_id:_ = ()
let set_composite_size _id _atom _su _size = ()
let atom_parameter _fun_id _id _atom = ()
let atom_local_variable _id _atom = ()
let atom_global _id _atom = ()
let set_member_offset ~str_id:_ ~fld_id:_ _ofs = ()
let set_bitfield_offset ~str_id:_ ~fld_id:_ ~bit_ofs:_ ~byte_ofs:_ ~size:_ = ()
