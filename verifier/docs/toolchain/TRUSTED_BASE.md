# T. Trusted base

What a reader must read to know what a C-level result says, and what the result assumes without proof.
Entry: [TOOLCHAIN.md](../TOOLCHAIN.md).
Paths are relative to `verifier/SafeCompCert/` unless stated otherwise.


**Rule.** A per-program C-level result is stated, and only stated, in Csem terms. The trusted files contain
definitions and statements only and mention no internal notion of the toolchain (the WP judgement, `SpecOK`, memory
injections, …). What is trusted is the **module** that declares a constant, not its namespace.

### <a id="t1"></a>T1. General vocabulary (every project)

| § | module | lines | defines | matters for |
|---|---|---|---|---|
| <a id="t1-1"></a>T1.1 | `CsemTCB.lean` | 513 | `CSem_eval_call`, `CSem_call_returns`, `CSem_call_stops`, `CSem_spec_holds`, `CSem_fun_spec_holds`, `CSem_call_safe`, `CSem_fun_safe`, `CSem_safe`; any client: `CFunDef`, `CGlobDef`, `CLib`, `compsOf`, `varsOf`, `Isolated`, `ContainsC` (the any-client heads used by the statements of record are in `CsemTCBAnyWF.lean`, T1.9) | soundness |
| <a id="t1-2"></a>T1.2 | `CallRun.lean` | 64 | `RunUntil`: runs up to the first state satisfying a stop predicate (its few lemmas need not be read) | soundness |
| <a id="t1-3"></a>T1.3 | `NameIdent.lean` | 70 | `NameIdent.ofString`: the identifier of a C name under CompCert's `-canonical-idents` | soundness |
| <a id="t1-4"></a>T1.4 | `CsemTCBNonVacuity.lean` | 50 | `CSem_fun_pre_reached` | vacuity only |
| <a id="t1-5"></a>T1.5 | `CsemTCBReturns.lean` | 73 | `CSem_fun_returns`, `CSem_fun_returns_any` (over the premise `CsemTCBAnyWF.SafeCAcceptedWF`) | vacuity only |
| <a id="t1-6"></a>T1.6 | `CsemTCBLibState.lean` | 230 | `libView`, `LawFamily`, `libStateLaws`, `FunContract`, `CSem_lib_contract[_reached]` (`CSem_lib_contract_any`: in `CsemTCBAnyWF.lean`), `ViewOK`, `AllocStoreP`, `PreCoversLib` | soundness (contracts), coverage |
| <a id="t1-7"></a>T1.7 | `CsemTCBPreCover.lean` | 179 | `ValIn`, `AllocStore`, `ValCasted`, `ValuesCasted`, `ArgsTyped`, `PreCovers` | coverage only |
| <a id="t1-8"></a>T1.8 | `CsemTCBMem.lean` | 53 | re-exports `ArrayAt`, `ArrayRO`, `locRange`, `Modifies` (defined in `CsemTCBMemDefs.lean`), `Sorted`; defines `WritableAt` | soundness |
| <a id="t1-9"></a>T1.9 | `CsemTCBAnyWF.lean` | 83 | any-client forms (namespace `CsemTCBAnyWF`): `clientFirstUnused`, the scope premise `SafeCAcceptedWF p := VerifierWF.checkProgram clientFirstUnused p = [] ∧ LocalStore.checkProgram p = true`, `CSem_fun_spec_holds_any`, `CSem_fun_safe_any`, `CSem_lib_contract_any` | soundness (which clients are covered: premise position only) |

Line counts measured 2026-11-20. All except `CsemTCB` and `CallRun` are definitions only.


**T1.9 `CsemTCBAnyWF`**: the any-client forms of every statement of record, `CSem_fun_spec_holds_any`, `CSem_fun_safe_any`,
`CSem_lib_contract_any`, over the scope premise `SafeCAcceptedWF`. The premise only decides which clients are covered
(premise position). The `Decidable` instance of the premise and its projections
`SafeCAcceptedWF.wf`, `SafeCAcceptedWF.check` are declared in the namespace `SafeCompCert.CsemTCBAnyWF` by the
non-trusted module `CsemDirect/AnyClient/TCBAny.lean`: trust is per module, so a reader of T1.9 reads only the file
`CsemTCBAnyWF.lean`. The provenance checker
trusts it as the any-client part of `CsemTCB` (`ProvenanceCheck.anyParts`).


#### T1.1 `CsemTCB`

- `CSem_eval_call S p fd args m t v m'`: big-step evaluation of one call without a continuation, defined as
  `CSem_call_returns S p fd args Kstop m t v m'`.
- `CSem_spec_holds S p fd Pre Post`: partial correctness of the definition `fd` at every call reachable from an initial
  state of `p`; `CSem_fun_spec_holds S p f Pre Post`: the same for the global with identifier `NameIdent.ofString f`.
- `CSem_safe S p`: no reachable stuck Csem state (absence of undefined behaviour relative to `S`, every evaluation order).
- `CSem_call_safe S p fd Pre`: no stuck state in any reachable call of `fd` satisfying `Pre`, before its own return,
  through `CSem_call_stops` (a run of the call up to its return or a state without a step); `CSem_fun_safe` by name.
- "Undefined behaviour" is relative to the CompCert C semantics (signed overflow wraps in Csem; see
  [TOOLCHAIN.md](../TOOLCHAIN.md#what-the-guarantee-means-for-a-binary)).
- Any-client vocabulary (`CLib`, `ContainsC`) and the scope premise `SafeCAcceptedWF` ([T1.9](#t1-9)).


#### T1.3 `NameIdent`

- Encoding (`Camlcoq.pos_of_string`): starting from `1`, the bytes of the name from the last to the first are appended
  in the low bits, `0-9a-zA-Z_` as 6-bit codes, any other byte as the 6-bit escape `63` and its 8 bits.
- The by-name definitions of `CsemTCB` designate functions and composite tags through it.
- Its properties are proved, not trusted (`NameIdentFacts`): injective on ASCII names, never `0`, never in
  `[65536, 131071]` where the toolchain's temporaries are numbered.
- Every program extracted with `--name-ids` checks that the exporter's identifiers are exactly this encoding
  (`<Mod>Names.names_canonical`, [T3.3](#t3-3)).

#### T1.4–T1.5 Non-vacuity and termination vocabulary

- `CSem_fun_pre_reached S p f Pre`: some call of the function named `f`, reachable from an initial state of `p`,
  satisfies `Pre` and returns (a `Callstate fd args k m` with `Pre m args x` and a `CSem_call_returns` run of it).
  The statement of the enforced non-vacuity witnesses.
- `CSem_fun_returns[_any]`: may-termination statements of the `<Proj>Returns` files, never premises;
  trusted whenever imported.


#### T1.6 `CsemTCBLibState`

Library contracts for APIs with internal state.

- `libView p F`: the blocks of the library's globals by C name.
- `LawFamily R σ` (`laws p V r`, `cov V r`, `holds r m s`, `prot V r m s`): `prot` gives the locations of old blocks a
  coverage set-up for a call in state `s` must not write.
- `libStateLaws st σ₀`: library-global state; a representation `Rep : Mem → σ → Prop` depending only on the state
  variables `st`, `RepFrame`, representing `σ₀` in `Genv.initMem p` (`LibRepLaws`); every location of an old block protected.
- `FunContract R`: name, logical variables, pre/postcondition reading the view and the representation.
- `AllocStoreP prot m0 m`: `AllocStore`'s steps plus stores of `ValIn` values at non-negative offsets into old blocks,
  outside `prot`. With `libStateLaws`' protection it is exactly `AllocStore` (`CsemLibStateFacts.allocStoreP_iff`).
- `PreCoversLib`: coverage over every view and every representation allowed by `L.cov`, with set-ups `AllocStoreP (L.prot V r m0 s)`.
- Checked by `Testing/LibContractCheck`.


#### T1.7 `CsemTCBPreCover`

- `ValIn m v`: a pointer into a block of `m`.
- `AllocStore m0 m`: `m` is set up from `m0` by allocations `Mem.alloc m 0 hi` with `0 ≤ hi ≤ 2^64`; by `malloc` calls
  (the port's `ExtcallMallocSem`, the semantics of `EF_malloc`: a block `[-8, sz)` with the size header at `-8`);
  and by stores of `ValIn` values at non-negative offsets into fresh blocks. A C store writes at
  `Ptrofs.unsigned o ≥ 0`, so a set-up cannot rewrite a `malloc` header, which no C execution does.
- `ValCasted v ty`: CompCert's `val_casted` (`cfrontend/Cop.v`, LGPL), one constructor per case; `ValuesCasted vs tys`:
  same length and `ValCasted` position by position.
- `ArgsTyped p f args`: the arguments are cast to the parameter types of `f` (`typeOfFundef` and `ValuesCasted`).
- `PreCovers p f Pre D abs`: `covers` (from every `Mem.Wf` memory, every `d ∈ D` is accepted by `Pre` at a set-up memory
  with typed, non-`Vundef`, `ValIn` arguments and `abs x = d`), `exact` (`Pre m args x → D (abs x)`), `determined`
  (`abs x` is fixed by the memory and the arguments). Statement of the enforced coverage witnesses.
- Per program, `Testing/CD<Alg>Dom.lean` (definitions only): the domains `D` and abstractions `abs`, memory-free.
  A reader reads `D` and `abs` instead of the memory-level clauses of a precondition. Meaning: coverage, not soundness.


#### T1.8 `CsemTCBMem`

- Re-exports under `CsemTCB` the memory predicates of the specifications (`ArrayAt`, `ArrayRO`, `locRange`, `Modifies`,
  `Sorted`). They are defined in `CsemTCBMemDefs.lean` (see T1) and `ListSegments.lean`, about `Mem` and lists only.
- `ArrayAt` and `ArrayRO` also use `IsInt z` (`-2^31 ≤ z ≤ 2^31 - 1`, same file, not re-exported).
- Defines `WritableAt m b o n` (the `n` `int` cells at `b`, `o` are writable, contents arbitrary): the single trusted
  definition for write-only and work buffers. The graph family keeps two equivalent wrappers over it, `CDGraph2.WBuf`
  and `CDMstSupport.WrOk`, with the no-wrap and valid-block conditions.

### <a id="t2"></a>T2. Per-project trusted files

| § | pattern | content | example |
|---|---|---|---|
| <a id="t2-1"></a>T2.1 | `Testing/CD<Family>Spec.lean`, other `*Spec.lean` | mathematical predicates, definitions only | `CDSortsSpec`, `CDBigNumSpec`, `CDStringSpec`, `CDRangeSpec`, `CDGraphSpec`, `CDGraphMemSpec` (graph layouts in memory, block records), `CDMstSpec` |
| <a id="t2-2"></a>T2.2 | `Testing/CD<Alg>Csem.lean`, other `*Csem.lean` | `<Alg>VarsC`, `<Alg>PreC`, `<Alg>PostC`, theorems `_spec`, `_fun_safe`, `_safe` | `CDInsertionSortCsem` |
| <a id="t2-3"></a>T2.3 | `Testing/CD<Alg>AnyClient.lean`, other `*AnyClient.lean` | `<Fn>Lib : CLib`, `_spec_any`, `_fun_safe_any` | `CDInsertionSortAnyClient` |
| T2.3a | `Testing/CD<Alg>Dom.lean`, other `*DomSpec.lean` | input domains `D`, abstractions `abs`, memory-free | `CDInsertionSortDom` |
| T2.3b | `Testing/<Proj>Returns.lean` | `CSem_fun_returns[_any]` statements | `CDInsertionSortReturns` |
| <a id="t2-4"></a>T2.4 | the provenance instance's `config` | the full trusted-module list of a library project | `Testing/XXHProvenance.lean` (`xxhTrusted`) |

#### T2.1 Family spec files

- The spec files import only `CsemTCBMem` (hence Csem) and, for `CDGraphMemSpec` and `CDMstSpec`, `CDGraphSpec`.
- Some definitions keep the namespace where they were first written, to leave the proofs unchanged: `CDKahnInv.GraphOkN`,
  `CDKahnInv.HasCycle` (in `CDGraphSpec`); `CDSupport.GraphAt`, `CDGraph2.WBuf`, `CDKruskalWP.KRanges`, `CDDijkstraWP2.DjRanges`,
  `CDComponentsWP.CRanges`, `CDPrimWP3.PrimRanges` over `CDSupport.RangesDisjoint`/`CDSupport.StructDisjoint` (in `CDGraphMemSpec`).
  Proof modules use them as `abbrev`s or `rfl`-equal copies. The provenance check works by module; moving them would break
  the dot notation of the proofs for no gain in assurance.

#### T2.2 Statement files `CD<Alg>Csem`

- `<Alg>PreC` is a structure with documented, tagged fields: arguments, memory, (spec pre), (contract), (C realism),
  (no overflow). `<Alg>PostC` is a self-contained formula over the trusted vocabulary.
- `<alg>_spec` also for the secondary functions (`insert_at`, `find_min`, `swap`); every function with a `_spec` has
  `<alg>_fun_safe` with the same `PreC`. Each is proved by a short term (the record theorem).
- `p := getOK (makeProgram types defs pub mainId) mk_ok` in `CD<Alg>Prog.lean` (`getOK`/`isOK` in namespace
  `FinalNonVacuity`, defined in `Testing/ResOK.lean`; `Ctypes.makeProgram` of the port on the exporter's data of
  `CD<Alg>Src`). `mk_ok : isOK (makeProgram …) = true` is a kernel `decide`; `p` does not depend on its proof.
- The exporter's table `CD<Alg>Src.names` is not part of the statements (checked by `CD<Alg>Names.names_canonical`).
- Proof namespaces are not opened globally (only `open CD<Alg> (p)`; proofs use `open … in` or qualified names), so a
  name in `PreC`/`PostC` cannot resolve to a proof-side definition.


#### T2.3 Any-client files `CD<Alg>AnyClient`

- The libraries `<Fn>Lib : CLib` (entries from `CD<Alg>Src`) and `<fn>_spec_any`, `<fn>_fun_safe_any`, reusing the
  trusted `PreC`/`PostC` of `CD<Alg>Csem`, each proved by a short term (`open … in`).
- The proof modules (`CsemDirect/Record/CD<Alg>Any`, the client-generic bodies) are not opened globally.
- A library may list global variables (`vars := varsOf CD<Alg>.p ["<name>", …]`).


### <a id="t3"></a>T3. What the trusted definitions rely on (assumed, not proved)

| § | assumption | what could go wrong |
|---|---|---|
| <a id="t3-1"></a>T3.1 | **Csem of the port**: `CompCert/Cfrontend/CsemRel` (`Step`, `InitialState`, `FinalState`); `Csem.globalenvC`; `Ctypes.makeProgram` (computes the composite layout); `Globalenvs.initMem`, `Genv.findSymbol`, `Genv.findFunctPtr`; the memory model; the x86-64 parameters `Archi` | Csem departs from ISO C (see [TOOLCHAIN.md](../TOOLCHAIN.md#what-the-guarantee-means-for-a-binary)) |
| <a id="t3-2"></a>T3.2 | **`LibcSpec.libc`** (`Libc*.lean`), and its may-fail variant `LibcSpecMay.libcMay` / `withMayFail S` ([T3.6](#t3-6)): what an external call may do; a call outside its domain is stuck | a domain **too large** (a call steps where C leaves it undefined) or results **too few** (outcomes the real libc can produce are omitted) weaken `CSem_safe`; extra results (e.g. `getchar` reading a byte after `EOF`) only strengthen it |
| <a id="t3-3"></a>T3.3 | **The C → Lean front end** | `p` may not be the C you wrote |
| <a id="t3-4"></a>T3.4 | **The Lean kernel**, all theorems, including the `decide +kernel` computations of `p`, the passes, tables and runs | — |
| <a id="t3-5"></a>T3.5 | **Your own specifications** `PreC`/`PostC` and the definitions they use | a weak `PostC` or an unsatisfiable `PreC` gives a true but useless theorem (hence the non-vacuity and coverage checks in [T1.4](#t1-4)–[T1.7](#t1-7)) |
| <a id="t3-7"></a>T3.7 | **The intrinsics specification** (SSE2, MMX, SSE, SSE3, SSSE3, BMI1, AVX, AVX2) `Intrin.libcIntrinMay` (`Intrin/Spec.lean`, `Intrin/CoreSpec.lean`, `Intrin/Sse2<Group>Spec.lean`, `Intrin/MmxArithSpec.lean`, `Intrin/MmxLogicSpec.lean`, `Intrin/MmxMiscSpec.lean`, `Intrin/SseArithSpec.lean`, `Intrin/SseCmpSpec.lean`, `Intrin/SseConvSpec.lean`, `Intrin/SseShuffleSpec.lean`, `Intrin/SseMemSpec.lean`, `Intrin/SseMxcsrSpec.lean`, `Intrin/SseMmxSpec.lean`, `Intrin/Sse3Spec.lean`, `Intrin/Ssse3Spec.lean`, `Intrin/Bmi1Spec.lean`, `Intrin/AvxFpArithSpec.lean`, `Intrin/AvxConvSpec.lean`, `Intrin/AvxShuffleSpec.lean`, `Intrin/AvxMemSpec.lean`, `Intrin/Avx2IntArithSpec.lean`, `Intrin/Avx2ShuffleSpec.lean`, `Intrin/Avx2MemSpec.lean`, `Intrin/Avx2GatherSpec.lean`): the intrinsics of the replacement headers `include/emmintrin.h`, `mmintrin.h`, `xmmintrin.h`, `pmmintrin.h`, `tmmintrin.h`, `bmiintrin.h`, `avxintrin.h` and `avx2intrin.h` as external calls with the meaning of the instruction GCC emits, for programs extracted against those headers (`_mm_malloc` and `_mm_free`, `include/mm_malloc.h`, are plain C over `malloc`/`free`, no entry: [T3.7](#t3-7-sse2)) | a lane computed differently from the instruction makes a partial-correctness statement describe another behaviour; a domain **too large** (a call that steps where the instruction would not run) weakens `CSem_safe`; a stub prototype that does not match the real intrinsic means `p` is not the C a native build compiles ([T3.7](#t3-7-sse2)) |

#### T3.2 libc and input

- `LibcSpec.libc` has `getchar` (any byte or `EOF` at each call, recorded in the trace), so `CSem_safe LibcSpec.libc p`
  covers every standard input.
- The statements of record are over `LibcSpecMay.libcMay` (T3.6), which extends `LibcSpec.libc`.
  `LibcSpec.libcNoInput` (the libc without inputs) is defined in the same module.

#### <a id="t3-6"></a>T3.6 Allocation that may fail

Every program extracted with `tools/csem-extract.sh` uses `-malloc-may-fail` by default, and every statement of record
is over a may-fail specification (`LibcSpecMay.libcMay` or `LibcSpecMay.withMayFail S`).


The specification: `LibcSpecMay.libcMay` (`SafeCompCert/LibcSpecMay.lean`,
`SafeCompCert/LibcMallocMay.lean`, definitions only) is `LibcSpec.libc` with
three entries in front: `malloc` at `(sig (xlong) xptr (cc none f f))`,
`calloc` and `realloc` (replacing their `libc` entries); the same three
entries in front of an extension of `libc`
give `LibcSpecMay.withMayFail S` (`libcMay = withMayFail LibcSpec.libc`).  Each is
`MayFail name sizes sem`: every transition of the never-fail semantics `sem`
(`ExtcallMallocSem`, the semantics of the builtin `EF_malloc`; `CallocSem`;
`ReallocSem`), unchanged, plus, wherever `sem` returns a pointer, an
out-of-memory outcome: the null pointer, the memory unchanged (for `realloc`:
the old object intact, C11 7.22.3.5p4), and one event
`Event_syscall name [EVlong n, ...] (EVint 0)` (`oomEvent`, the `size_t`
arguments).  So every call may fail, independently of the others and of the
size (an over-approximation of real out-of-memory conditions, except for
`realloc(p, 0)`: caveat below), a success
remains possible for every size (`malloc(SIZE_MAX)` may succeed: the memory
model has no bound), a successful call allocates exactly as `EF_malloc` does
(same size header, so `EF_free`, `realloc` and the `EF_malloc` lemmas apply),
the domain is unchanged (a call stuck in the never-fail model, e.g. `realloc`
of a pointer it does not accept, is still stuck: no failure outcome there),
`calloc` keeps its overflow rule (deterministic `NULL`, no event), and the
failure is in the trace, so `libcMay` is determinate given the trace
(`ExtSpecTraceDeterminate`), the hypothesis of the transfer theorems; a run
without failure event has exactly the transitions and the trace of the
never-fail model.  The stack is still unbounded.  `malloc` reaches this entry
in every program extracted by `tools/csem-extract.sh`:
the exporter option `-malloc-may-fail`, passed by the pipeline, prints the declaration of `malloc`, which
CompCert's elaborator maps by name to `EF_malloc` (fixed by the port, never
failing whatever the specification), as the ordinary external
`EF_external "malloc" sg`, `sg` being the signature the elaborator gives every
other external declaration (`Ctypes.signature_of_type`); nothing else in the
program changes (`free` stays `EF_free`).  Under `LibcSpec.libc` that
external has no transition; under `libcMay` a program extracted without the
option keeps a never-failing `malloc`.  A statement over `libcMay` is about
the program `p` of its `<Mod>Src` (read: `EF_external "malloc"` in the
declaration of `malloc`).  `ProvenanceCheck.checkMallocMayOf` rejects both
mismatches: a trusted statement over a may-fail specification whose program (or
library) contains `EF_malloc`, and a may-fail program under a specification
without the may-fail entries (`ProvenanceCheck.mallocMayErrors`).

**Caveat, `realloc(p, 0)`**: the may-fail `realloc` keeps the never-fail
model's choice for size `0` (`LibcRealloc.lean`, "Choices": `p` freed, a
fresh block of size `0`) and adds the failure with `p` intact; glibc frees
`p` and returns `NULL`, an outcome in neither branch (C17: implementation-
defined whether the old object is freed; C23: undefined).  So
`q = realloc(p, n); if (!q) free(p);` is proved safe at `n = 0` but frees
`p` twice on glibc; the statements do not cover glibc's `realloc(p, 0)`
(caveat in `LibcMallocMay.lean`).


#### <a id="t3-7-sse2"></a>T3.7 Intrinsics (SSE2, MMX, SSE, SSE3, SSSE3, BMI1, AVX, AVX2)

`Intrin/Spec.lean` (trusted, definitions only; track intrinsics-simd) specifies the intrinsics of the replacement
headers `include/emmintrin.h` (SSE2), `pmmintrin.h` (SSE3) and `tmmintrin.h` (SSSE3), each including
the one below it as GCC's headers do, `mmintrin.h` (MMX: the arithmetic, the logic, compare and shift, and the `EMMS`, conversion, pack, interleaving and set sub-groups: all of GCC 11's `<mmintrin.h>`, its 129 functions; it can be included alone,
as GCC's), `xmmintrin.h` (SSE: the arithmetic and logic, the compare, the conversion, the set, shuffle and move, the load, store, prefetch and fence, the `MXCSR` accessor and the `__m64` integer sub-groups, all 155 functions of GCC 11's `<xmmintrin.h>`, with GCC's macros `_MM_SHUFFLE` and `_MM_TRANSPOSE4_PS` defined as GCC's, the latter expanding to the intrinsics of the instructions GCC's builtins emit, GCC's prefetch hints `enum _mm_hint` (`_MM_HINT_*`) and GCC's `MXCSR` constants (`_MM_EXCEPT_*`, `_MM_MASK_*`, `_MM_ROUND_*`, `_MM_FLUSH_ZERO_*`); it can be included alone, as GCC's, and includes `mmintrin.h` first, then `mm_malloc.h` (`_mm_malloc`, `_mm_free`, below) as GCC's; `emmintrin.h` includes it at its end, so that the MMX, then the SSE entries follow SSE2's in the table; the type `__m128` and the in-C floating-point lane helpers both share are in `include/proofcert-common/m128.h`), `bmiintrin.h` (BMI1, reached through `x86gprintrin.h`) and `avxintrin.h` (AVX:
the floating-point, conversion, set/cast/insert/extract/permute/shuffle/blend and load/store sub-groups) and `avx2intrin.h` (AVX2: the integer arithmetic, logic, compare and shift, the shuffle, permute, blend, pack and broadcast, the masked load and store, and the gather sub-groups: all of GCC 11's `<avx2intrin.h>`, with its alias macros `_mm_broadcastsi128_si256` and `_mm_broadcastsd_pd` defined as GCC's, expanding to the intrinsics they name; the umbrellas `immintrin.h` and `x86intrin.h` include all of them), as external
calls: the table `intrinsics`, assembled from the group modules `Intrin/Sse2<Group>Spec.lean`, `Intrin/MmxArithSpec.lean`, `Intrin/MmxLogicSpec.lean`, `Intrin/MmxMiscSpec.lean`, `Intrin/SseArithSpec.lean`, `Intrin/SseCmpSpec.lean`, `Intrin/SseConvSpec.lean`, `Intrin/SseShuffleSpec.lean`, `Intrin/SseMemSpec.lean`, `Intrin/SseMxcsrSpec.lean`, `Intrin/SseMmxSpec.lean`, `Intrin/Sse3Spec.lean`,
`Intrin/Ssse3Spec.lean`, `Intrin/Bmi1Spec.lean`, `Intrin/AvxFpArithSpec.lean`, `Intrin/AvxConvSpec.lean`, `Intrin/AvxShuffleSpec.lean`, `Intrin/AvxMemSpec.lean`, `Intrin/Avx2IntArithSpec.lean`, `Intrin/Avx2ShuffleSpec.lean`, `Intrin/Avx2MemSpec.lean` and `Intrin/Avx2GatherSpec.lean`, each entry written in the vocabulary of `Intrin/CoreSpec.lean`. It is
trusted by the instance `Testing/SimdAdd4Provenance.lean` (statements of `tests/calldag/simd_add4.c`).

- **How the calls look.** A program using intrinsics is extracted against the replacement headers in their default
  proof mode, not the compiler's: the vector types are structures (`__m128i`, `__m128d`, `__m128` of 16 bytes aligned
  on 16, `__m64` of 8) and each intrinsic an external function. After the exporter's struct passing a vector
  argument is passed by address, a scalar by value, and a returned vector is written through a hidden first
  argument. An entry is a name, a `Shape` (the kinds of the arguments: vector, scalar, pointer loaded from, stored
  to or updated; the kind of the result) and an `Op`; its signature is `Shape.sig`. The entries match only these
  signatures; any other name or signature falls through to `LibcSpec.libc`, where an intrinsic has no transition
  (stuck).
- **Meaning.** The instruction (or short sequence) GCC 11 emits for the intrinsic, as Intel defines it, with the
  default `MXCSR` (round to nearest even, exceptions masked, no flush-to-zero, no denormals-are-zero: `0x1F80`). The
  model does not track `MXCSR` (decision of the track owner, 2026-12-15): every floating-point entry assumes the
  default control, and the six exception flags (bits 0–5) are not tracked. Since the `MXCSR` sub-group this
  assumption is **enforced** at `_mm_setcsr` and GCC's `_MM_SET_*` helpers: they have a transition only for a value
  that keeps the default control and has zero reserved bits 16–31 (the flags are free), so a program that changes
  the rounding mode, unmasks an exception or sets flush-to-zero or denormals-are-zero does not verify; `_mm_getcsr`
  gives the default control with any flags (`IntrSem.scalarRel`). What stays assumed is the control at the start:
  the environment's `MXCSR` when the program, or a verified function called by any client, starts (Linux starts a
  process with `0x1F80`; a client may change it before the call by means outside the model). `IntrSem`: every input is read first
  (vector arguments and loads with `Mem.loadbytes`, scalars as `encodeVal`), then the operation computes, then the
  result is written (`Mem.storebytes`) at the hidden destination or at the stored pointer, or returned; no event,
  nothing else in memory changes. An operation either computes on plain bytes (`Op.bytes`; integers as in Intel's
  pseudo-code, floating point with CompCert's `CFloat`/`CFloat32`, whose NaN rules are x86's) or moves memvals as
  they are (`Op.copy`, the loads and stores, as `memcpy` does), or selects (`Op.select`, `PSHUFB`: computes on its
  index bytes, moves the selected data bytes as they are), or selects lane by lane (`Op.lanes`, the AVX blends,
  permutes, shuffles, inserts and extracts; maintainer decision of 2026-12-15 for the operations that only move
  data: the last input is the index, a vector or the constant `int` of an immediate form, cut into lanes; each
  index lane of plain bytes selects data bytes, moved as they are, or zero bytes; an index lane with an `Undef` byte
  or a pointer fragment gives an undefined result lane, all its bytes `Undef`, and leaves the other lanes as
  computed), or relates (`Op.rel`, with the constructors
  `IntrSem.vecRel` for a returned vector: `_mm_rcp_ps`, `_mm_rsqrt_ps`, `_mm_rcp_ss`, `_mm_rsqrt_ss`, `_mm256_rcp_ps` and `_mm256_rsqrt_ps`,
  whose result Intel bounds but does not fix; the additions and multiplications that allow either operand order; and
  `IntrSem.scalarRel` for a returned scalar, added with the `MXCSR` sub-group: `_mm_getcsr`, `_MM_GET_EXCEPTION_STATE`,
  any value of the untracked exception flags, of the size of the result's chunk, returned as `decodeVal`, memory
  unchanged; the inputs must
  be plain bytes and every result the relation allows is a possible result, so a statement holds for every
  processor within the bound; `Op.run` gives no result for it). The masked loads and stores and the calls that
  store at several places (decision of the track owner, 2026-12-15) have their own argument kinds:
  `Arg.maskLoad w` (read by `readArgs`) and `Arg.maskStore w`, `Arg.storePart off n al` (read by `readArgsW`,
  constructor `IntrSem.writes`): the mask is the input of the following argument, plain bytes (computed on), lane
  `i` of `w` bytes selected by its sign bit; a masked load reads only the selected lanes (`loadLanes`, zero bytes
  elsewhere), a masked store writes only them (`laneWrites`); the writes are performed one after the other, those
  of the later arguments first (`storeWrites`). For the entries without such arguments `IntrSem.writes` adds no
  transition (a `store` or `update` argument makes `readArgsW` fail; the other entries with a `void` result are
  `.copy []`, where it is the transition of `IntrSem.none`). The gathers (decision of the track owner, 2026-12-15)
  have the argument kind `Arg.gather w wi nl masked` (read by `readArgs`) and, for the masked forms, the operation
  `Op.gatherMerge w nl n`: the index is the input of the following argument (signed lanes of `wi` bytes,
  `idxLanes`), the mask, when `masked`, the input of the argument after it (`gatherSel`), the scale the input of the
  last argument (1, 2, 4 or 8, `gatherScale`); index and mask are plain bytes (computed on), every lane; lane
  `i < nl` of `w` bytes is read at offset `o + sext(index_i) * scale` of the base pointer's block (an integer, not
  wrapped, non-negative) only if selected (`gatherLanes`, zero bytes elsewhere), and the masked forms take the lanes
  not selected from their source vector (`mergeLanes`); the result bytes after the `nl` lanes are zero.
  The prefetch (decision of the track owner, 2026-12-15) has one more argument kind, `Arg.anyPtr` (read by
  `readArgs`), a pointer not accessed, any `Vptr`, `Vint` or `Vlong` (not `Vundef`), giving no input.
- **Departures from the hardware, all stricter.** A computing intrinsic whose operand has an uninitialised byte or a
  pointer byte has no transition (maintainer decision of 2026-12-09: reading an uninitialised vector is a proof
  failure, not undefined lanes); an access outside a CompCert block is stuck, although the hardware may read or
  write past an object within mapped pages. A statement over this specification therefore also proves that these
  cases do not occur. One assumption goes the other way: alignment (of the aligned loads and stores) is checked on
  the offset within the block, which assumes blocks start at 16-aligned addresses (true of glibc's `malloc`, of
  stack frames and of 16-aligned globals), and at 32-aligned addresses for the aligned 32-byte loads and stores of
  AVX and AVX2 (maintainer decision of 2026-12-15: a documented gap; true of stack frames and 32-aligned globals,
  not of glibc's `malloc`, which aligns to 16, so the hardware may fault on an access the model accepts).
- **Notes per group.**
  - Constant arguments (shuffles, byte shifts, `_mm_extract_epi16`, `_mm_insert_epi16`): the `int` read unsigned; the shuffles use its low 8 bits, as GCC does with any constant; a value GCC rejects (above 255 for the byte shifts, above 7 for extract/insert) has no transition.
  - Shift counts: an `int` count (`_mm_slli_epi16` …) is read unsigned, as GCC passes a run-time count, so `_mm_srai_epi16(a, -1)` fills each lane with its sign bit and `_mm_slli_epi16(a, -1)` gives 0; a count vector uses its low 64 bits. Only run-time counts are tested (GCC folds constant ones).
  - The register moves (`_mm_move_epi64`, `_mm_move_sd`, `_mm_movepi64_pi64`, `_mm_movpi64_epi64`) and the six casts copy memvals as the loads and stores do, so they accept an uninitialised vector; every other operation needs plain bytes.
  - `_mm_undefined_pd`/`_mm_undefined_si128` give 16 uninitialised bytes (any value is correct; a later computation on them is stuck). The in-C versions return zeros, and they have no differential test.
  - One thread: `_mm_lfence` and `_mm_mfence` do nothing (no differential test), the non-temporal stores (`_mm_stream_*`) are plain stores, and `_mm_clflush` changes nothing but needs one readable byte at its address (stricter).
  - Float to integer (`_mm_cvt[t]*`, `_mm256_cvt[t]*`): x86's integer indefinite (`0x80000000`, `0x8000000000000000`) on NaN, infinity or out of range.
  - `_mm_maskmoveu_si128` reads and writes back all 16 destination bytes (the unselected ones unchanged), so it needs them readable and writable, since the hardware writes only the selected bytes but Intel documents that it may signal faults on the others (implementation specific).
  - `_mm_add_pd` and `_mm_mul_pd` allow each lane in either operand order (decision of 2026-12-15): GCC may emit the instruction with the operands swapped (it treats them as commutative), and the orders differ only when both lanes are NaNs, so either operand's NaN is a possible result; the in-C versions return the first operand's. The `_sd` forms keep the written order (their high lane comes from the first operand, and GCC does not swap them: measured).
  - `_mm_comi*_sd` and `_mm_ucomi*_sd` follow GCC 11 on unordered operands (it reads one flag of `COMISD`): `eq`, `lt`, `le` give 1, `gt`, `ge`, `neq` give 0; Intel's description gives 0 for all but `neq`. Another compiler or version may differ.
  - SSE3: the single-precision operations (`_mm_addsub_ps`, `_mm_hadd_ps`, `_mm_hsub_ps`) use CompCert's `CFloat32`, whose NaN rule is x86's as for doubles; in a horizontal operation the lower lane is the first operand (`a0 + a1`), as measured with GCC 11. The duplicating moves (`MOVSHDUP`, `MOVSLDUP`, `MOVDDUP`) copy memvals, as the SSE2 moves do, and `_mm_loaddup_pd`, `_mm_lddqu_si128` are loads without alignment.
  - SSSE3: every operation has a 128-bit (`_epi`) and a 64-bit `__m64` (`_pi`) form. `_mm_shuffle_epi8`/`_pi8` (`PSHUFB`) select: the index bytes must be plain bytes, the selected data bytes are moved as they are (an uninitialised or pointer byte goes to the result, where the SSE2 shuffles `PSHUFD`/`PSHUFLW`/`PSHUFHW` need plain bytes), since the instruction is a byte selection, often applied to partly initialised data. `_mm_alignr_epi8`/`_pi8`: GCC accepts the constants 0 … 255 (measured), any other has no transition, as for the SSE2 byte shifts. GCC 11 computes `_mm_alignr_pi8` with SSE2 shifts, not `PALIGNR` (its difftest checks the values only).
  - AVX floating point (`Intrin/AvxFpArithSpec.lean`): the 256-bit arithmetic is lane by lane on CompCert's `CFloat32`/`CFloat` as for SSE2 and SSE3 (horizontal operations within each 128-bit half), but `_mm256_add_*`/`_mm256_mul_*` allow each lane in either operand order (decision of 2026-12-15: GCC may swap the operands, measured: with an operand in memory GCC 11 folds it into the second source), so either operand's NaN is a possible result when both are NaNs; the in-C versions return the first operand's, and the difftests keep both operands in registers so that the native build uses the written order. The single-precision square root is defined as the port's `CFloat.sqrt` (Lean's IEEE square root). Constants: the compare predicates 0 … 31 (`imm mod 16` is Intel's table; bit 4 only chooses signalling, no value), the rounding controls 0 … 15 (bits 0–1 the mode, bit 2 the `MXCSR` mode, i.e. nearest even, bit 3 no value), the dot-product masks 0 … 255; any other value, which GCC rejects, has no transition. `_mm256_dp_ps` follows Intel's pseudo-code (products of the lanes of bits 4–7, sums `(t0 + t1) + (t2 + t3)` rounded at each step, in each half). `_mm256_round_*` keeps the sign of a zero result and quiets a NaN. `_mm_cmp_sd`/`_ss` copy the upper lanes of the first operand. The tests read sign bits (`_ps`, `_pd`) or all bits (`si256`) and return 0 or 1.
  - `_mm256_rcp_ps`, `_mm256_rsqrt_ps` (decision of the track owner, 2026-12-15): any result within Intel's relative error `1.5 * 2^-12`, finite and of the sign of the operand (`rcpOk`, `rsqrtOk`, exact integer comparisons); the special cases exact as in the SDM: a NaN gives the NaN quieted, a zero or a **denormal** the infinity of its sign (the SDM treats denormal inputs as zero; measured), an infinity the zero of its sign (`rcp`), `+inf` gives `+0` and a negative value the default NaN (`rsqrt`); a zero is also allowed for `rcp` from `|x| ≥ 1.11111111110100000000000B * 2^125`, where the SDM lets the processor flush a tiny result. The in-C functions return the correctly rounded values (a refinement); `tests/intrin/difftest/bound_rcp.c` (run by `check.sh`) checks the processor's and the in-C results against the bound.
  - AVX conversions (`Intrin/AvxConvSpec.lean`): the lane conversions of SSE2 (`cvtD`, `cvttD`, CompCert's `ofInt`, `toSingle`, `ofSingle`) on four or eight lanes, the narrowing forms (`_mm256_cvtpd_ps`, `_mm256_cvt[t]pd_epi32`) returning a 128-bit vector and the widening ones (`_mm256_cvtepi32_pd`, `_mm256_cvtps_pd`) taking one; the integer indefinite `0x80000000` as above. `_mm256_cvtsi256_si32`, `_mm256_cvtsd_f64` and `_mm256_cvtss_f32` return the low lane's bits (the `float` as `xsingle`, chunk `Mfloat32`, the first intrinsic with a `float` result) and, as their SSE2 forms, compute: every byte of the 32-byte vector must be plain, not only the low lane's (stricter than the hardware).
  - AVX set, cast, insert, extract, permute, shuffle and blend (`Intrin/AvxShuffleSpec.lean`; maintainer decision of 2026-12-15: the operations that only move data move bytes as they are): the casts, the `_mm256_set_m128*` forms, the interleavings and duplicating moves are moves (`Op.copy`); the immediate forms (blend, shuffle, permute, `permute2f128`, insert, extract) are `Op.lanes` with the constant as the index; `_mm256_blendv_*` (by the sign bit of each mask lane) and `_mm*_permutevar_*` (by the index bits of each index lane) are `Op.lanes` lane by lane, so a mask or index lane with an `Undef` byte or a pointer fragment gives an undefined result lane and only that one. The widening casts `_mm256_castpd128_pd256`, `_mm256_castps128_ps256`, `_mm256_castsi128_si256` leave the upper 16 bytes undefined (`Piece.undef`; GCC documents them so, and their difftests compare the low 16 bytes), the `zext` forms zero them; `_mm256_undefined_*` give 32 `Undef` bytes (in-C: zeros, no difftest). The scalar extracts `_mm256_extract_epi8/16/32/64` move the selected lane (zero-extended for 8 and 16 bits) and need it plain (a returned scalar), not the other lanes. Constants (measured with GCC 11): any for `_mm256_shuffle_pd`/`_ps` (low 8 bits), 0 … 15 for `_mm256_blend_pd`, 0 … 255 for `_mm256_blend_ps`, `_mm*_permute_*`, `_mm256_permute2f128_*`, 0 … 1 for `insertf128`/`extractf128`, 0 … 7, 15, 31, 3 for the 32-, 16-, 8-, 64-bit `insert_epi*`/`extract_epi*`; any other value has no transition. `_mm256_zeroall`, `_mm256_zeroupper`: no argument, no data effect (registers are not modelled; no difftest). The `set` forms build from the bit patterns of their scalars (`float` arguments as `xsingle`, chunk `Mfloat32`). The in-C `_mm256_blendv_*` and `_mm*_permutevar_*` compute on their mask or index bytes, so their equivalence with the entries (to be proved) can cover only defined mask and index lanes.
  - AVX loads and stores (`Intrin/AvxMemSpec.lean`; decisions of the track owner, 2026-12-15): moves (`Op.copy`), memvals as they are, as SSE2's; the broadcasts from memory copy the loaded bytes into every lane. The aligned forms `_mm256_load_*`, `_mm256_store_*`, `_mm256_stream_*` need an offset that is a multiple of 32 (the alignment gap above); the unaligned forms, `_mm256_lddqu_si256`, the broadcasts and the masked forms none; the non-temporal stores are stores. `_mm*_maskload_*`/`_mm*_maskstore_*` access only the lanes whose mask sign bit is set (4 bytes for `_ps`, 8 for `_pd`): an unselected lane is never accessed, so it need not be in bounds, readable or writable, and a masked load gives zero there; the mask must be plain bytes, also in its unselected lanes (stricter), and the pointer must be a pointer even when no lane is selected (stricter: the hardware accepts any address then). `_mm256_loadu2_m128*(hi, lo)` load the low half from `lo` and the high half from `hi`; `_mm256_storeu2_m128*(hi, lo, a)` store the low half at `lo`, then the high half at `hi`, as GCC's header does, so where they overlap the high half wins. GCC's unaligned pointer types `__m256i_u` and `__m128i_u` are the plain vector types in the header's prototypes (the same pointer type for the exporter).
  - AVX2 integer arithmetic, logic, compares and shifts (`Intrin/Avx2IntArithSpec.lean`; decisions of the track owner, 2026-12-15): every operation computes (strict). The 256-bit instructions are the 128-bit ones of SSE2, SSSE3 and SSE4.1 on each 128-bit half (`half1`, `half2`, reusing the SSE2 and SSSE3 definitions unchanged): the same as lane by lane on 256 bits for the lane-wise operations, and Intel's definition for those that combine lanes within a half (`_mm256_hadd*`/`_mm256_hsub*`: in each half the pairs of `a`, then of `b`; `_mm256_madd*`, `_mm256_sad_epu8`, `_mm256_mul_ep*32`). `_mm256_mpsadbw_epu8` (`VMPSADBW`): the low half uses the control bits `imm[2:0]`, the high half `imm[5:3]`; GCC 11 accepts the constants 0 … 255 (measured), any other has no transition. `_mm256_cvtep*` (`VPMOVSX*`/`VPMOVZX*`) extend the low lanes of a 128-bit argument. Shift counts as SSE2's: an `int` count read unsigned (32 bits), a count vector (`__m128i`, also for the 256-bit shifts) by its low 64 bits, a logical shift by the lane width or more gives 0 and an arithmetic one fills the lane with its sign; the variable shifts `_mm*_sllv_*`, `_mm*_srlv_*`, `_mm*_srav_epi32` apply the same rule to each lane with the lane of the count vector at the same position, read unsigned at the lane width. `_mm256_movemask_epi8` returns the 32 sign bits as an `int` (bit 31 may be set).
  - AVX2 shuffles, permutes, blends, packs and broadcasts (`Intrin/Avx2ShuffleSpec.lean`; decisions of the track owner, 2026-12-15, decision (1) as for AVX): the packs `_mm256_packs_epi16/32`, `_mm256_packus_epi16/32` compute (saturation, strict; SSE2's `packsswb`, `packssdw`, `packuswb` and the SSE4.1 `packusdw` on each 128-bit half). Every other operation moves bytes as they are. The interleavings `_mm256_unpack*` and the broadcasts `_mm*_broadcast*` (from a register) are moves (`Op.copy`); the immediate forms (`alignr`, `blend_epi16`, `blend_epi32`, `shuffle_epi32`, `shufflehi/lo_epi16`, the byte shifts `bslli`/`slli_si256`/`bsrli`/`srli_si256`, `permute4x64`, `permute2x128` with its zeroing bits 3 and 7, `extracti128`, `inserti128`) are `Op.lanes` with the constant as the index, the bytes shifted in and the zeroed halves zero bytes; `_mm256_shuffle_epi8` (byte by byte, within each half: bit 7 gives a zero byte, else the low 4 bits select in the same half), `_mm256_blendv_epi8` (byte by byte, by the mask byte's sign bit) and `_mm256_permutevar8x32_epi32`/`_ps` (by 32-bit lanes, the low 3 bits of the index lane, across the halves) are `Op.lanes` lane by lane, so an index or mask byte or lane with an `Undef` byte or a pointer fragment gives an undefined result byte or lane and only that one. Within each 128-bit half, as Intel defines them: `VPACK*`, `VPALIGNR`, `VPSHUFB`, `VPSHUFD`, `VPSHUFHW`, `VPSHUFLW`, `VPSLLDQ`, `VPSRLDQ`, `VPBLENDW`, `VPUNPCK*`. Constants (measured with GCC 11): 0 … 255 for every immediate form (also `_mm256_shuffle_epi32`, unlike SSE2's `_mm_shuffle_epi32`), 0 … 1 for `extracti128`/`inserti128`; any other value has no transition. The in-C `_mm256_shuffle_epi8`, `_mm256_blendv_epi8` and `_mm256_permutevar8x32_*` compute on their index or mask bytes, so their equivalence with the entries (to be proved) can cover only defined index and mask lanes. Spot check `zstd_composition` (`Intrin/Avx2SpecCheck.lean`): the zstd decoder's `_mm256_permutevar8x32_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(a), b, 1), _mm256_castsi128_si256(idx))`, narrowed to 128 bits, is fully defined.
  - AVX2 masked loads and stores and the non-temporal load (`Intrin/Avx2MemSpec.lean`; decisions of the track owner, 2026-12-15, as for AVX's loads and stores): `_mm256_stream_load_si256` (`VMOVNTDQA`) is a load of 32 bytes moved as they are, at an offset that must be a multiple of 32 (the alignment gap above; the cache hint has no meaning in the model). `_mm*_maskload_epi32/64` and `_mm*_maskstore_epi32/64` (`VPMASKMOVD`, `VPMASKMOVQ`) are AVX's masked forms with 4- and 8-byte lanes (the same shapes and operations as `_mm*_maskload_ps/pd`, `_mm*_maskstore_ps/pd`): they access only the lanes whose mask sign bit is set, so an unselected lane need not be in bounds, readable or writable, and a masked load gives zero there; the mask must be plain bytes, also in its unselected lanes (stricter), the data move as they are, and the pointer must be a pointer even when no lane is selected (stricter). The pointer types are GCC's (`int const *`, `long long const *`, `__m256i const *`, written `const int *` …, the same type for the exporter).
  - AVX2 gathers (`Intrin/Avx2GatherSpec.lean`; decisions of the track owner, 2026-12-15): `_mm*_i32gather_*`, `_mm*_i64gather_*` and their masked forms `_mm*_mask_i*gather_*` (`VGATHERDPD`, `VGATHERQPD`, `VGATHERDPS`, `VGATHERQPS`, `VPGATHERDQ`, `VPGATHERQQ`, `VPGATHERDD`, `VPGATHERQD`), GCC 11's inline-function prototypes (`(base, index, scale)`, `(src, base, index, mask, scale)`, `scale` a constant `int`). Lane `i` of the result is the 4- or 8-byte element at `base + sext(index_i) * scale` if lane `i` is selected (the sign bit of mask lane `i`; every lane for the unmasked forms), else lane `i` of `src`; the lanes not selected are never accessed (their index may be anything). The number of lanes is the smaller of the result's elements and the index's lanes (`_mm_i32gather_pd`: 2, index lanes 2 and 3 unused; `_mm256_i64gather_ps`: 4, into a `__m128`); the result bytes after them are zero (`_mm_i64gather_ps`, `_mm_i64gather_epi32` and their masked forms: the upper 8 bytes, Intel's `DEST[MAXVL-1:64] ← 0`, checked on the processor). Stricter than the hardware: the address is an offset in the block of `base`, computed as an integer and not wrapped, so a negative or out-of-block offset has no transition (the hardware may gather from any address, e.g. absolute addresses with a null `base`); the pointer must be a pointer even when no lane is selected; the index and the mask must be plain bytes in every lane, also those not selected or not used. The loaded elements and the `src` lanes move as they are. `scale` must be 1, 2, 4 or 8 (GCC 11 rejects any other constant); another value has no transition. The pointer types are GCC's (`double const *` …, written `const double *` …; `long long int const *` written `const long long *`).
  - MMX arithmetic (`Intrin/MmxArithSpec.lean`; decisions of the track owner, 2026-12-15): `_mm_add_pi8/16/32`, `_mm_adds_pi8/16`, `_mm_adds_pu8/16`, `_mm_sub_pi8/16/32`, `_mm_subs_pi8/16`, `_mm_subs_pu8/16`, `_mm_madd_pi16`, `_mm_mulhi_pi16`, `_mm_mullo_pi16` on 8-byte `__m64` values (passed by address), the meaning of `PADDB` … `PMULLW` as Intel defines them on `%mm` registers; every operation computes (strict). The operations are SSE2's (`Intrin/Sse2IntArithSpec.lean`), unchanged, applied to the 64-bit values, of which the entry keeps the low 64 bits (`Op.ints 8`): each result lane depends only on the operand lanes at the same bit positions, so these are the 64-bit instructions. GCC's older names (`_m_paddb` … `_m_pmullw`), functions in GCC's header, are entries of their own with the shape and operation of the name they stand for (checked by `rfl` in `Intrin/MmxSpecCheck.lean`), each with its in-C function and its difftest. GCC 11 on x86-64 emits these instructions on the low 8 bytes of `%xmm` registers (the same lanes; the values were also compared on `%mm` registers, with `-mno-sse2`, once). `_mm_add_si64` and `_mm_sub_si64` (`PADDQ`/`PSUBQ` on `__m64`, SSE2 instructions declared by GCC's `<mmintrin.h>` when SSE2 is enabled, as on every x86-64; no `_m_` alias; added by M36 at the end of the module) are SSE2's `padd 64` and `psub 64` on the one 64-bit lane, modulo `2^64`.
  - MMX logic, compares and shifts (`Intrin/MmxLogicSpec.lean`; decisions of the track owner, 2026-12-15): `_mm_and_si64`, `_mm_andnot_si64`, `_mm_or_si64`, `_mm_xor_si64`, `_mm_cmpeq_pi8/16/32`, `_mm_cmpgt_pi8/16/32`, `_mm_sll_pi16/pi32/si64`, `_mm_slli_pi16/pi32/si64`, `_mm_sra_pi16/32`, `_mm_srai_pi16/32`, `_mm_srl_pi16/pi32/si64`, `_mm_srli_pi16/pi32/si64` on 8-byte `__m64` values, the meaning of `PAND` … `PSRLQ` as Intel defines them on `%mm` registers; every operation computes (strict, the count included). The operations are SSE2's (`Intrin/Sse2IntLogicSpec.lean`), unchanged, applied to the 64-bit values, of which the entry keeps the low 64 bits (`Op.ints 8`), as for the arithmetic. Shift counts as SSE2's: unsigned; a `__m64` count (`_mm_sll_*`, `_mm_srl_*`, `_mm_sra_*`, GCC 11's prototypes) is its whole 64-bit value, an `int` count (`_mm_slli_*` …) is read as an unsigned 32-bit value (GCC passes a run-time count zero-extended, `movd`), so `-1` is `2^32 - 1`; a count of the lane width or more gives 0, except for the arithmetic right shifts, which fill each lane with its sign bit. The `_m_` aliases (`_m_pand` … `_m_psrlqi`) are entries of their own, as for the arithmetic (checked by `rfl` in `Intrin/MmxSpecCheck.lean`).
  - MMX `EMMS`, conversions, packs, interleavings and sets (`Intrin/MmxMiscSpec.lean`; decisions of the track owner, 2026-12-15): `_mm_empty` (`EMMS`) has no argument and no data effect (the x87/MMX state is not modelled; GCC 11 emits `emms`), as the fences and `_mm256_zeroall`. `_mm_cvtsi32_si64` (`MOVD`) zero-extends its `int`, `_mm_cvtsi64_m64` (`MOVQ`) takes the 64 bits of its `long long`: they compute on the scalar's bytes (`Op.ints`), as SSE2's `_mm_cvtsi32_si128`, so a pointer passed as a `long long` has no transition. `_mm_cvtsi64_si32` (the low 32 bits) and `_mm_cvtm64_si64` (the 64 bits) are strict over the 8 bytes of the `__m64`, as SSE2's `_mm_cvtsi128_si32` and AVX's `_mm256_cvtsi256_si32`: an `Undef` byte or a pointer fragment anywhere in it, also beyond the low 32 bits, has no transition (stricter than the hardware). The packs `_mm_packs_pi16`, `_mm_packs_pi32`, `_mm_packs_pu16` (`PACKSSWB`, `PACKSSDW`, `PACKUSWB`) compute (saturation, strict): the low 64 bits of SSE2's pack of the 128-bit value with the first operand in its low half and the second in its high half, i.e. the lanes of the first operand saturated into the low half of the result, those of the second into the high half. The interleavings `_mm_unpackhi_pi8/16/32`, `_mm_unpacklo_pi8/16/32` (`PUNPCKH*`, `PUNPCKL*`) move bytes as they are (`Op.copy`, a fixed selection, as AVX's interleavings): `Undef` bytes and pointer fragments go to their place, the bytes not selected may hold anything. The `set` forms `_mm_setzero_si64`, `_mm_set_pi32/16/8`, `_mm_setr_pi32/16/8`, `_mm_set1_pi32/16/8` compute on the bytes of their scalar arguments, as SSE2's. GCC's other names are entries of their own with the shape and operation of the name they stand for (checked by `rfl` in `Intrin/MmxSpecCheck.lean`), each with its in-C function and its difftest (none for `_mm_empty`/`_m_empty`, which have no data effect): `_m_empty`, `_m_from_int`; `_m_from_int64`, `_mm_cvtsi64x_si64`, `_mm_set_pi64x` (for `_mm_cvtsi64_m64`); `_m_to_int`; `_m_to_int64`, `_mm_cvtsi64_si64x` (for `_mm_cvtm64_si64`); `_m_packsswb` … `_m_punpckldq`.
  - SSE arithmetic and logic (`Intrin/SseArithSpec.lean`; decisions of the track owner, 2026-12-15): `_mm_add/sub/mul/div/sqrt/min/max_ss/ps`, `_mm_rcp_ss/ps`, `_mm_rsqrt_ss/ps`, `_mm_and_ps`, `_mm_andnot_ps`, `_mm_or_ps`, `_mm_xor_ps` on the four binary32 lanes of a `__m128`, the meaning of `ADDSS` … `XORPS` as Intel defines them with the default `MXCSR`; every operation computes (strict: an `Undef` byte or a pointer fragment anywhere in an operand has no transition, also in the lanes a `_ss` form copies or ignores). The definitions are AVX's on 4 lanes (CompCert's `CFloat32`, x86's NaN rule, `minF`/`maxF`, `sqrtF`, `rcpOk`/`rsqrtOk`, `eitherOrder`) and SSE2's bitwise operations. The `_ss` forms compute lane 0 and copy lanes 1–3 of the first operand bit for bit (`_mm_sqrt_ss`, `_mm_rcp_ss`, `_mm_rsqrt_ss` have one operand). `_mm_add_ps` and `_mm_mul_ps` allow each lane in either operand order, as `_mm_add_pd` (GCC may swap them, measured: GCC 11 `-O2` folds a first operand in memory into `addps (%rdi),%xmm0`, and computes `_mm_add_ps(b, a)` next to `_mm_add_ps(a, b)` by the same instruction); the `_ss` forms keep the written order (GCC loads the first operand into the destination, measured). `_mm_rcp_ps`, `_mm_rsqrt_ps` allow any result within Intel's bound on each lane (AVX's `rcpOk`, `rsqrtOk`), `_mm_rcp_ss`, `_mm_rsqrt_ss` on lane 0, with lanes 1–3 of the operand exactly; checked by the bound test, natively (legacy and VEX encodings) and in-C, on edge values, every exponent, 4 million random vectors, and once on all 2^32 inputs natively.
  - SSE compares (`Intrin/SseCmpSpec.lean`; decisions of the track owner, 2026-12-15, as SSE2's double compares): `_mm_cmp{eq,lt,le,gt,ge,neq,nlt,nle,ngt,nge,ord,unord}_{ss,ps}`, `_mm_comi{eq,lt,le,gt,ge,neq}_ss`, `_mm_ucomi{eq,lt,le,gt,ge,neq}_ss`, the meaning of `CMPSS`, `CMPPS`, `COMISS`, `UCOMISS` as Intel defines them with exceptions masked; every operation computes (strict, also in the lanes a `_ss` form copies or a `comi` ignores). The definitions are AVX's (`Avx.cmpRow`, `Avx.cmpP`, `Avx.cmpps 4`, `Avx.cmpss`) with the fixed predicate of each intrinsic, on CompCert's `CFloat32.compare` (NaNs unordered, `+0 = -0`). The `_ss` forms give lane 0 and lanes 1–3 of the first operand, also `gt`, `ge`, `ngt`, `nge`, which GCC 11 computes with the operands swapped (`CMPLTPS` … on `(b, a)`) and then moves lanes 1–3 back from the first operand (`movss(a, cmpltss(b, a))` in its header; measured, `cmpltps %xmm0,%xmm1; movss %xmm1,%xmm0`). `_mm_comi*_ss` and `_mm_ucomi*_ss` follow GCC 11 on unordered operands, as the `_sd` forms (it reads one flag of `COMISS`, measured again for `_ss`): `eq`, `lt`, `le` give 1, `gt`, `ge`, `neq` give 0; Intel's description gives 0 for all but `neq`. Another compiler or version may differ.
  - SSE conversions (`Intrin/SseConvSpec.lean`; decisions of the track owner, 2026-12-15, as SSE2's conversions): `_mm_cvtss_si32/si64`, `_mm_cvttss_si32/si64`, `_mm_cvtps_pi32`, `_mm_cvttps_pi32`, `_mm_cvtsi32_ss`, `_mm_cvtsi64_ss`, `_mm_cvtpi32_ps`, `_mm_cvtpi16_ps`, `_mm_cvtpu16_ps`, `_mm_cvtpi8_ps`, `_mm_cvtpu8_ps`, `_mm_cvtpi32x2_ps`, `_mm_cvtps_pi16`, `_mm_cvtps_pi8`, `_mm_cvtss_f32`, the meaning of `CVTSS2SI`, `CVTTSS2SI`, `CVTPS2PI`, `CVTTPS2PI`, `CVTSI2SS`, `CVTPI2PS` as Intel defines them with the default `MXCSR` (GCC 11 computes the `__m64` forms on the low halves of `%xmm` registers: `movq; cvtps2dq`, `cvtdq2ps` and shuffles); every operation computes (strict, also in the lanes a form copies or ignores, and over the whole vector for the scalar results, as M25 decided for `_mm256_cvtss_f32`). The lane conversions are SSE2's (`cvtD`, `cvttD`: rounded to nearest even or truncated, the integer indefinite `0x80000000` or `0x8000000000000000` for a NaN, an infinity or out of range; CompCert's `CFloat32.ofInt`, `CFloat32.ofLong`: rounded to nearest even, once). `_mm_cvtsi32_ss`/`_mm_cvtsi64_ss` keep lanes 1–3 of the first operand, `_mm_cvtpi32_ps` lanes 2–3. Seven are GCC 11's sequences, specified as what the sequence computes: `_mm_cvtpi16_ps`, `_mm_cvtpu16_ps`, `_mm_cvtpi8_ps`, `_mm_cvtpu8_ps` (the four 16-bit lanes, or the low four bytes, sign- or zero-extended, converted exactly; bytes 4–7 of the 8-bit forms ignored but computed on), `_mm_cvtpi32x2_ps` (the two lanes of each `__m64`, rounded), `_mm_cvtps_pi16` (the four lanes rounded to 32-bit integers, then `PACKSSDW`: signed saturation to 16 bits, in which **the integer indefinite gives `-32768`**, also for a NaN or a large positive value such as `3e9`; `40000.0` gives 32767) and `_mm_cvtps_pi8` (then `PACKSSWB` with 0: the indefinite gives `-128`, bytes 4–7 zero). `_mm_cvtss_f32` returns the bits of lane 0 as a `float`. GCC's other names (`_mm_cvt_ss2si`, `_mm_cvtss_si64x`, `_mm_cvt_ps2pi`, `_mm_cvtt_ss2si`, `_mm_cvttss_si64x`, `_mm_cvtt_ps2pi`, `_mm_cvt_si2ss`, `_mm_cvtsi64x_ss`, `_mm_cvt_pi2ps`) are entries of their own with the shape and operation of the name they stand for (checked by `rfl` in `Intrin/SseSpecCheck.lean`), each with its in-C function and its difftest.
  - SSE set, shuffle and moves (`Intrin/SseShuffleSpec.lean`; decisions of the track owner, 2026-12-15, as AVX's set/shuffle sub-group): `_mm_undefined_ps`, `_mm_setzero_ps`, `_mm_shuffle_ps`, `_mm_unpackhi_ps`, `_mm_unpacklo_ps`, `_mm_movehl_ps`, `_mm_movelh_ps`, `_mm_movemask_ps`, `_mm_set_ss`, `_mm_set1_ps`, `_mm_set_ps1`, `_mm_set_ps`, `_mm_setr_ps`, `_mm_move_ss`, the meaning of `SHUFPS`, `UNPCKHPS`, `UNPCKLPS`, `MOVHLPS`, `MOVLHPS`, `MOVMSKPS`, `MOVSS` (between registers) as Intel defines them. The operations that only move data move bytes as they are (`Undef` bytes and pointer fragments go to their place, the bytes not selected may hold anything): `_mm_shuffle_ps`, a selection by a constant, is `Op.lanes` with the constant as a one-lane index (AVX's `immSel`); GCC 11 accepts every `int` constant and uses its low 8 bits (measured, `-O2` and `-O0`), so every constant has a transition; the fixed selections `_mm_unpackhi_ps`, `_mm_unpacklo_ps`, `_mm_movehl_ps`, `_mm_movelh_ps`, `_mm_move_ss` are `Op.copy`. The `set` forms compute on the bytes of their `float` arguments (strict), as SSE2's and AVX's (`_mm_set_ps` the highest lane first, `_mm_setr_ps` lane 0 first, `_mm_set_ss` lanes 1–3 `+0.0`); `_mm_setzero_ps` computes zeros; `_mm_movemask_ps` computes the four sign bits as an `int` (strict over the whole vector). `_mm_undefined_ps` gives 16 `Undef` bytes, where the in-C function returns zeros (more defined, as `_mm_undefined_pd`), and has no difftest. `_mm_set_ps1` is an entry of its own with the shape and operation of `_mm_set1_ps` (checked by `rfl` in `Intrin/SseSpecCheck.lean`), with its in-C function and its difftest. GCC's macros `_MM_SHUFFLE` and `_MM_TRANSPOSE4_PS` are defined in both modes as GCC's (the transpose with `_mm_unpacklo_ps`, `_mm_unpackhi_ps`, `_mm_movelh_ps`, `_mm_movehl_ps` on `__m128` where GCC calls the builtins of the same instructions on `__v4sf`); they have no entry.
  - SSE loads, stores, prefetch and fences (`Intrin/SseMemSpec.lean`; decisions of the track owner, 2026-12-15, as SSE2's and AVX's loads and stores): `_mm_prefetch`, `_mm_loadh_pi`, `_mm_storeh_pi`, `_mm_loadl_pi`, `_mm_storel_pi`, `_mm_load_ss`, `_mm_load1_ps`, `_mm_load_ps1`, `_mm_load_ps`, `_mm_loadu_ps`, `_mm_loadr_ps`, `_mm_store_ss`, `_mm_store_ps`, `_mm_storeu_ps`, `_mm_store1_ps`, `_mm_store_ps1`, `_mm_storer_ps`, `_mm_stream_pi`, `_mm_stream_ps`, `_mm_maskmove_si64`, `_m_maskmovq`, `_mm_sfence`, `_mm_pause`. The loads and stores move memvals as they are (`Op.copy`), the broadcasting and reversing forms too; alignment 16 for `MOVAPS`, `MOVNTPS`, `_mm_loadr_ps`, `_mm_store1_ps`, `_mm_store_ps1` and `_mm_storer_ps`, as Intel documents (`_mm_store1_ps` stricter than GCC 11, which stores it with `MOVUPS`), none for `MOVSS`, `MOVHPS`, `MOVLPS`, `MOVUPS`, `_mm_load1_ps` and `_mm_stream_pi` (`MOVNTQ`; GCC 11 emits `MOVNTI` on x86-64); a non-temporal store is a store. `_mm_maskmove_si64(a, mask, p)` (`MASKMOVQ`; GCC 11 emits `MASKMOVDQU` on the zero-extended operands, at `p` moved down) stores byte `i` of `a` at `p + i` where bit 7 of mask byte `i` is set, as SSE2's `_mm_maskmoveu_si128` on 8 bytes (`[.vec 8, .vec 8, .update 8]`, `Op.maskMerge`): it reads the 8 bytes at `p` and writes them back, the unselected ones unchanged, so all 8 must be in bounds, readable and writable, also the unselected ones, since Intel documents that `MASKMOVQ` may signal faults on bytes whose mask bit is 0 (implementation dependent); `a` and the mask plain bytes, the pointer a `Vptr` even when nothing is selected (stricter). `_mm_prefetch` accesses nothing and changes nothing, for any pointer value (`Arg.anyPtr`: valid or not, null or an integer; not `Vundef`) and any hint (GCC 11 accepts every constant and uses its low 3 bits; it is a function in both modes of the header, where GCC has a macro when not optimizing); `_mm_sfence` and `_mm_pause` do nothing; these three have no difftest. `_mm_load_ps1`, `_mm_store_ps1` and `_m_maskmovq` are entries of their own with the shape and the operation of the name they stand for (checked by `rfl` in `Intrin/SseSpecCheck.lean`), each with its in-C function and its difftest; `Intrin/SseSpecCheck.lean` also proves, on every memory and on a concrete one, that a prefetch of an invalid pointer has a transition and that a `MASKMOVQ` whose unselected bytes are out of bounds has none.
  - SSE `MXCSR` accessors (`Intrin/SseMxcsrSpec.lean`; decision of the track owner, 2026-12-15: default `MXCSR` only): `_mm_getcsr`, `_MM_GET_EXCEPTION_STATE`, `_MM_GET_EXCEPTION_MASK`, `_MM_GET_ROUNDING_MODE`, `_MM_GET_FLUSH_ZERO_MODE`, `_mm_setcsr`, `_MM_SET_EXCEPTION_STATE`, `_MM_SET_EXCEPTION_MASK`, `_MM_SET_ROUNDING_MODE`, `_MM_SET_FLUSH_ZERO_MODE` (GCC defines the eight helpers as inline functions over `_mm_getcsr`/`_mm_setcsr`; each is an entry of its own here). An `MXCSR` value is allowed (`csrOk`) when its bits 6–31 are those of `0x1F80` (reserved bits 16–31 zero), its bits 0–5 any. `_mm_getcsr` returns any allowed value (`Op.rel`, `IntrSem.scalarRel`); `_mm_setcsr(x)` has a transition, with no effect, exactly when `x` is allowed (a reserved bit faults on the hardware, `#GP`; a change of the control is outside the model); `_MM_GET_EXCEPTION_STATE` any value of bits 0–5, `_MM_GET_EXCEPTION_MASK` `0x1F80`, `_MM_GET_ROUNDING_MODE` and `_MM_GET_FLUSH_ZERO_MODE` 0; each `_MM_SET_*(x)` has a transition, with no effect, exactly when GCC's definition `_mm_setcsr((_mm_getcsr() & ~MASK) | x)` has one for some allowed value of `_mm_getcsr` (`setVia`, written as GCC's definition): derived and spot-checked, `x & ~0x1FBF = 0` for `EXCEPTION_STATE`, `ROUNDING_MODE` and `FLUSH_ZERO_MODE` (so only `_MM_ROUND_NEAREST` and `_MM_FLUSH_ZERO_OFF`), `x & ~0x3F = 0x1F80` for `EXCEPTION_MASK`. The in-C functions: `_mm_getcsr` returns `0x1F80` (one allowed value), `_mm_setcsr` does nothing, the helpers are GCC's definitions over them. The difftests compare only what the model fixes (the native build reads the processor's flags): `_mm_getcsr` with the flags masked out, `_MM_GET_EXCEPTION_STATE` after clearing the flags with `_mm_setcsr(0x1F80)`, the setters on allowed arguments only, checking that the control is still the default. `_MM_SET_DENORMALS_ZERO_MODE` and `_MM_GET_DENORMALS_ZERO_MODE` (GCC's `<pmmintrin.h>` macros) are not defined.
  - SSE integer intrinsics on `__m64` (`Intrin/SseMmxSpec.lean`; decisions of the track owner, 2026-12-15: the instructions as Intel defines them, computing strictly, the extract as SSE2's; the move of the two selections by a constant decided by the track, journal M44): `_mm_extract_pi16`, `_mm_insert_pi16`, `_mm_max_pi16`, `_mm_max_pu8`, `_mm_min_pi16`, `_mm_min_pu8`, `_mm_movemask_pi8`, `_mm_mulhi_pu16`, `_mm_shuffle_pi16`, `_mm_avg_pu8`, `_mm_avg_pu16`, `_mm_sad_pu8`, the meaning of the 64-bit `PEXTRW`, `PINSRW`, `PMAXSW`, `PMAXUB`, `PMINSW`, `PMINUB`, `PMOVMSKB`, `PMULHUW`, `PSHUFW`, `PAVGB`, `PAVGW`, `PSADBW` as Intel defines them (GCC 11 emits them on the low 8 bytes of `%xmm` registers, `PSHUFLW` for `PSHUFW`). The maximum, minimum, high multiply, averages and sum of absolute differences compute (strict), with MMX's `mm` (the low 8 bytes) and SSE2's operations unchanged (`pmaxs`, `pmaxu`, `pmins`, `pminu`, `pmulhuw`, `pavg`, `psadbw`: each result lane depends only on the operand lanes at the same positions, so the low 64 bits are the 64-bit instruction; `PSADBW`'s sum in bits 0–15); `_mm_movemask_pi8` computes the eight sign bits as an `int` (strict); `_mm_extract_pi16` returns lane `imm`, zero-extended, strict over the whole `__m64`, as SSE2's `_mm_extract_epi16`. `_mm_insert_pi16` and `_mm_shuffle_pi16`, selections by a constant, move bytes as they are (`Op.lanes` with the constant as a one-lane index, AVX's `immSel`, as the AVX inserts and `_mm_shuffle_ps`; SSE2's `_mm_insert_epi16` and `_mm_shufflelo_epi16`, decided earlier, compute); the insert's data are the 8 bytes of `a` then the 4 bytes of the `int` `d`, of which bytes 0–1 are moved. Constants (measured, GCC 11, `-O2` and `-O0`): the extract and the insert accept 0 … 3 (no transition for the others, which GCC rejects), the shuffle every `int` constant, of which it reads the low 8 bits. GCC's `_m_` names (`_m_pextrw`, `_m_pinsrw`, `_m_pmaxsw`, `_m_pmaxub`, `_m_pminsw`, `_m_pminub`, `_m_pmovmskb`, `_m_pmulhuw`, `_m_pshufw`, `_m_pavgb`, `_m_pavgw`, `_m_psadbw`) are entries of their own with the shape and operation of the name they stand for (checked by `rfl` in `Intrin/SseSpecCheck.lean`), each with its in-C function and its difftest.
  - BMI1 (no vector: scalars in and out, `unsigned short`/`int`/`long long`): `TZCNT` of 0 is the width (16, 32, 64); `BEXTR` with a start of the width or more gives 0, with a length of the width or more every bit from the start; `_bextr_u32`/`_u64(x, start, len)` keep the low 8 bits of `start` and `len`, as GCC's header does; `BLSMSK` of 0 is all ones. The `__` and `_` spellings are two entries with the same operation.
- **What to check when reviewing.** That each operation is the instruction (Intel's pseudo-code, lane by lane); that
  each shape is how the exporter passes the C prototype; that the prototypes of the header are those of GCC's
  intrinsics (the header is part of the front end, [T3.3](#t3-3)).
- **Checked mechanically.** `Intrin/SigCheck.lean` (generated by `tools/intrin/gen_sigs.py`, regenerated by merge
  gate 6): the table has exactly the intrinsics of the headers (read through the top of their chain), in their
  order, at the signatures the exporter prints for a call of each (a probe extracted by `tools/csem-extract.sh`), and
  the two modes of the headers declare the same prototypes. Kernel evaluations on concrete values in
  `Intrin/Sse2SpecCheck.lean`, `Intrin/Sse3SpecCheck.lean`, `Intrin/Ssse3SpecCheck.lean`,
  `Intrin/Bmi1SpecCheck.lean`, `Intrin/AvxSpecCheck.lean` (there, the processor's approximate reciprocals are
  proved within the bound of the entries by `decide`), `Intrin/Avx2SpecCheck.lean`, `Intrin/MmxSpecCheck.lean` and
  `Intrin/SseSpecCheck.lean` (the processor's approximations too).
- **Validation.** The in-C statements of the intrinsics in the headers (`-DSPEC_IN_C`) are compared with the
  processor's instructions by `tests/intrin/difftest/check.sh` (merge gate, full mode only; one test per intrinsic,
  generated by `tests/intrin/difftest/gen_tests.py`; edge values, exhaustive where they combine into at most 2^24
  cases, and 2 million random inputs; the native build of an SSE3 test with `-msse3`, of an SSSE3 test with `-mssse3`, of a BMI1 test with `-mbmi`, of an AVX test with `-mavx`, of an AVX2 test with `-mavx2`, of an MMX or SSE test with no flag; `_mm256_rcp_ps`, `_mm256_rsqrt_ps`, `_mm_rcp_ps`, `_mm_rsqrt_ps`, `_mm_rcp_ss` and `_mm_rsqrt_ss` have no test of equality but the bound test `bound_rcp.c`, on edge values, every exponent and 4 million random vectors, built natively with `-mavx`, natively without a flag (the SSE forms in their legacy encodings) and in-C; it also checks that the `_ss` forms copy lanes 1–3). That checks the in-C statements, not the Lean model: the proof that the Lean
  model agrees with them is to come (until then the Lean entries are checked only by review and by the kernel
  evaluations above).
- **`_mm_malloc` and `_mm_free`** (GCC's `<mm_malloc.h>`, which GCC's `<xmmintrin.h>` includes; decision of the track
  owner, 2026-12-15: "C over malloc"; journal M45). Not intrinsics: `include/mm_malloc.h`, included by `xmmintrin.h`
  right after `mmintrin.h` as GCC's, defines them as plain C functions, the same in both modes, with no entry in the
  table and no trusted Lean definition. `_mm_malloc(size, align)` returns `malloc(size)` if `align` is a power of two
  no larger than 32 and `NULL` otherwise; `_mm_free(p)` is `free(p)`. A program calling them is extracted with these
  bodies, so their meaning is that of `malloc` and `free` in `LibcSpec` (allocation that may fail, [T3.6](#t3-6)),
  and what is trusted is the header's C text, as for every header the front end reads ([T3.3](#t3-3)): a reviewer
  checks that the bodies say what the comment says. Model choice, differing from GCC 11's header (`posix_memalign`):
  every alignment up to 32 is met only under the alignment assumption above (blocks at 32-aligned addresses; natively
  the in-C build's glibc `malloc` aligns to 16); an alignment above 32 gives `NULL` here, aligned memory in GCC's;
  GCC's raises 1 … 4 to `malloc` or `sizeof(void *)`, here 1, 2, 4 are plain `malloc` as 8, 16, 32; 0 and the
  non-powers of two give `NULL` in both; GCC's never sets `errno` (measured), here a failed `malloc` sets it as
  glibc's does (the model has no `errno`). `tools/intrin/gen_sigs.py` leaves them out of `Intrin/SigCheck.lean` by
  name (`C_FUNCTIONS`), after checking that both modes define them with the same prototype and neither declares them
  `extern`; `tests/intrin/difftest/test_malloc.c` compares GCC's header with ours (valid, invalid and large
  alignments, the block written and read back, alignment to `align` natively and to `min(align, 16)` in-C, the large
  alignments each against its own documented result).
- **Not covered.** Our `<xmmintrin.h>`, unlike GCC's, does not include `<emmintrin.h>`:
  the replacement headers declare only those of GCC 11's `<emmintrin.h>`, `<mmintrin.h>` (all of it), `<xmmintrin.h>` (all of its 155 functions), `<pmmintrin.h>`, `<tmmintrin.h>` and
  `<bmiintrin.h>`, and the floating-point arithmetic, compare, test, conversion, set, cast, insert, extract, permute, shuffle, blend, load and store intrinsics of `<avxintrin.h>`, and the integer arithmetic, logic, compare, shift, shuffle, permute, blend, pack, broadcast, masked load and store, non-temporal load and gather intrinsics of `<avx2intrin.h>` (all of GCC 11's, with its two alias macros `_mm_broadcastsi128_si256` and `_mm_broadcastsd_pd`), and a program that also includes the compiler's other headers conflicts with their types. The
  umbrellas `<immintrin.h>`, `<x86intrin.h>` and `<x86gprintrin.h>` include only the covered headers: an intrinsic
  of another extension (SSE4.1, BMI2, LZCNT, POPCNT, …) is undeclared, so a program calling it does not
  extract. `_mm_monitor` and `_mm_mwait` (GCC's
  `<pmmintrin.h>` includes `<mwaitintrin.h>`): they wait for another thread's store and compute nothing; a call of
  them does not extract (undeclared).
- **Allocation.** `libcIntrinMay` is `LibcSpecMay.withMayFail libcIntrin`, the form check R requires ([T3.6](#t3-6)).

#### T3.3 Front end

- The C file goes through `gcc -m64 -E` (preprocessing), a C → s-expression exporter selected by
  `tools/csem-extract.sh --exporter rust|ocaml` (default `rust`), and the printer `tests/csyntax2lean.lean`, which
  writes `<Mod>Src.lean` (program and `names`). Options: `-fall`, with `--name-ids` `-canonical-idents`, and
  `-malloc-may-fail` (the declaration of `malloc` printed as `EF_external "malloc"`, [T3.6](#t3-6)). Driver:
  `tools/csem-extract.sh` ([PROVE_A_FUNCTION.md](../PROVE_A_FUNCTION.md#4-extraction)).
- **What is trusted in each exporter mode:**
  - `--exporter rust` (default): trusts `compcert-port/tools/csyntax2sexp-rs/`, the std-only Rust implementation of
    CompCert's parser, elaborator, `C2C.ml`, and initializer translator for `x86_64-linux` (no opam/OCaml/Coq
    needed).
  - `--exporter ocaml`: trusts `csyntax2sexp-lgpl`, built from CompCert 3.17's own LGPL-dual OCaml/Coq front end
    (`cparser/`, `cfrontend/C2C.ml` patched, and our initializer translator and driver; built via
    `exporter/build.sh` with a link gate that rejects any non-LGPL unit, see `exporter/README.md` and
    [PROVE_A_FUNCTION.md](../PROVE_A_FUNCTION.md#2-setup)).
  - In both modes, `gcc -m64 -E` and `tests/csyntax2lean.lean` are trusted. Users who want extra assurance against
    parser/elaborator bugs in the Rust implementation can build the OCaml/Coq exporter and either extract directly
    with `--exporter ocaml` or run `tools/check-exporters.sh` to verify that both exporters produce byte-identical
    s-expressions on their C files.
- The theorem is about the Lean term `p`; that `p` is the C file you wrote is trusted (read `<Mod>Src.lean` if in
  doubt). `<Mod>Prog` (`mk_ok`, `p := getOK (makeProgram types defs pub mainId) mk_ok`) and `<Mod>Names`
  (`names_canonical`), printed by `csem-extract.sh --prog-module`, add nothing to trust: fixed texts over `<Mod>Src`
  whose facts the kernel checks.
- Identifiers: the trusted claim is that CompCert's elaborator, in `-canonical-idents` mode (its own upstream mode,
  `Camlcoq.use_canonical_atoms`, printed in arbitrary precision by the exporter), gives every global of `p` (function,
  variable, composite tag) the identifier `NameIdent.ofString` of its C name, after renaming clashing non-public names.
  This lets a by-name statement designate `<fn>` by `NameIdent.ofString "<fn>"`. It is cross-checked:
  `<Mod>Names.names_canonical` (kernel) checks every identifier of the exporter's table, so a mistake in the Lean model
  of the encoding, or a program extracted without `--name-ids`, fails the build or the provenance instance. Csem never
  depends on identifier values, only on their equality.
- Two exporter options shape `p` and are part of this trusted front end: `csem-extract.sh` always maps the checkout
  path out of `__FILE__` (`-Wp,-fmacro-prefix-map=…`), so `assert`'s file-name string is relative to `verifier/` and no
  program depends on the checkout; and `--cflags` may add a front-end rewrite. miniz's units containing
  `tinfl_decompress` are elaborated with `-funstructured-switch` (also enabled by `-fall`), which rewrites the
  Duff's-device coroutine `switch` into a `switch` of `goto`s before the Csyntax program is produced. The theorems are
  about that program; the rewrite is unverified, like the rest of the elaboration.
- GCC's `vector_size` and `mode` attributes replace a type and have no `Csyntax` counterpart. CompCert 3.17's front
  end drops them, so the OCaml/Coq exporter exports the scalar base type (`unsigned int
  __attribute__((vector_size(16)))` becomes one `unsigned int`). The Rust exporter (the default) rejects them; fixing
  the OCaml/Coq exporter needs a patched `cparser/Elab.ml` and is not done.
- CompCert 3.17's `cparser/Ceval.ml` casts both operands of `&&` and `||` to `int` before testing truthiness (fixed
  upstream in `AbsInt/CompCert#625`), so the OCaml/Coq exporter folds integer constant expressions like
  `(1ULL << 32) && 1` and `0 || (1ULL << 32)` to `0`. The Rust exporter (the default) tests the uncast operands and
  folds them to `1`; fixing the OCaml/Coq exporter needs a patched `cparser/Ceval.ml` and is not done.


### <a id="t4"></a>T4. Not trusted (kernel-checked)

| category | modules |
|---|---|
| generated facts | `<Mod>Prog`, `<Mod>Names` (kernel-checked facts over `<Mod>Src`) |
| scope code | `VerifierWF.checkProgram` and `CsemDirect.LocalStore.checkProgram` as code (trusted only as the scope premise `SafeCAcceptedWF`, [T1.9](#t1-9)) |
| proof library | the WP calculus `CsemDirect/WP/`, the transport `CsemDirect/Transport/`, the any-client layer `CsemDirect/AnyClient/`, the libc rules `CsemDirect/Libc/` |
| per program | the proof modules under `CsemDirect/`, the record modules `CsemDirect/Record/`, witnesses |
| tactics | the `csp_*` tactics (they build proofs) |
| interpreters | the executable `Cstrategy` of `CsemDirect/Exec/` used for non-vacuity (proved against the semantics) |

Axioms of every statement of record: `propext`, `Classical.choice`, `Quot.sound` only (check
with `#print axioms`). A `CSem_fun_pre_reached` witness may add the one configured
`native_decide` axiom of its Boolean execution check (authorised and recommended for that check
only: the exact generated axiom in `nativePreReachedAxioms`, default `[]`, of
`SafeCompCert.Testing.PreReachedCheck`, and the witness module with its exact number of uses in the
allowlist of `verifier/tests/check_native_decide.py` — `verifier/tests/native_decide_allow.txt` in
this tree, `--allow FILE` for a standalone project; configuration and example in
[PROVE_A_FUNCTION.md](../PROVE_A_FUNCTION.md#8-non-vacuity)); for that Boolean alone the Lean
compiler and runtime, the C compiler, the shared libraries and the `@[implemented_by]` / `@[csimp]` of the evaluated
closure are trusted, the kernel replay does not rerun it, and no statement of record,
trusted module, `PreCovers`, `Returns`, covered-client or `names_canonical` witness may
depend on it. Precompiling the evaluated closure is optional and affects speed only.

