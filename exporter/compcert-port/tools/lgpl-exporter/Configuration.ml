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
(* Configuration for csyntax2sexp-lgpl: the x86_64-linux target.

   Our own module (compcertlean), replacing CompCert's driver/Configuration.ml
   (not consulted).  The two values read by
   the LGPL modules linked into the exporter are `system` (cparser/Lexer.mll)
   and `elf_target` (cfrontend/C2C.ml).  The preprocessor command is the one
   `csyntax2sexp-x86` runs with compcert-port/.lake/compcert-x86/compcert.ini
   (`prepro`, `prepro_options` of that file), observed by running it with `-v`;
   the driver (ExportSexpLgplDriver.ml) adds the remaining options. *)

let system = "linux"
let elf_target = true

let prepro = ["gcc"]
let prepro_options = ["-m64"; "-U__GNUC__"; "-U__SIZEOF_INT128__"; "-E"]
