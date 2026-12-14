(*
   Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
   SPDX-License-Identifier: LGPL-2.1-or-later
   Part of csyntax2sexp-lgpl, the exporter of the release package (exporter/README.md):
   our replacement of a CompCert 3.17 module, written from 2026-11-04 to 2026-11-04 (dates of its history in the
   development repository); it translates no CompCert file. Like every CompCert-related file of this
   package, it is distributed under the GNU Lesser General Public License, version 2.1 or (at your
   option) any later version: exporter/COPYING.LGPL-2.1. It is distributed in the hope that it will be
   useful, but WITHOUT ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS
   FOR A PARTICULAR PURPOSE. See the License for more details.
*)
(* Version strings for csyntax2sexp-lgpl.

   Our own module (compcertlean).  cparser/Diagnostics.ml (LGPL) prints these
   strings in its crash report; CompCert generates its own `Version` module at
   build time (driver/, not used).  The front end linked here is CompCert's
   3.17 cparser/C2C, hence the version number. *)

let version = "3.17"
let buildnr = ""
let tag = ""
let branch = ""
