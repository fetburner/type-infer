# Project summary

This is a Rocq (formerly Coq) formalisation of Algorithm W for an ML subset, with Garrigue's relaxed value restriction, covering soundness and completeness of type inference and type safety. Proofs are in `theories/*.v`; the package is `coq-type-infer`. The trusted specification is `Term.v` and `Typing.v` (the declarative type system), with the types and type schemes they use from `Types.v` and `TypeScheme.v`; Algorithm W and its proofs are in `Infer.v`, and type safety in `TypeSafety.v`.

## Verification

GitHub Actions tests Rocq 9.0.1, 9.1.1, 9.2.0, and 9.3.0 with MathComp 2.6.0, the one MathComp release with images for all four. CI runs in native GitHub Actions job containers, using the [verified root-checkout/coq-build approach](https://github.com/fetburner/type-infer/actions/runs/45754523835): checkout runs as root to access runner-owned files; the build runs as the image's `rocq` user in a temporary source copy with `HOME=/home/rocq`. The explicit Git safe-directory setting is scoped to the checked-out workspace.

Locally, run `bash scripts/run-verification.sh [version]` (default: 9.1.1); Docker is required (the images are amd64-only; on Apple Silicon they run under emulation). CI and the local script pin the same tested image digests, and both invoke `scripts/verify.sh` to build and install the package via opam/Dune. Keep the matrix images and local script pins in sync.

`scripts/verify.sh` also kernel-checks the installed library with `rocqchk -o` and fails if the context summary names any `TypeInfer` constant: an `Admitted` proof, an axiom, or a bypassed guard/positivity check. Never leave `Admitted`, `admit`, or new axioms in `theories/*.v`.

## Local development

The opam switch `type-infer` has Rocq 9.1, MathComp 2.6.0, and coq-lsp 0.2.5+9.1, matching the 9.1.1 CI image. One-time setup:

```sh
opam switch create type-infer ocaml-base-compiler.4.14.2 --no-switch \
  --repos=default,rocq-released=https://rocq-prover.org/opam/released
opam install --switch=type-infer dune rocq-prover coq-lsp.0.2.5+9.1 coq-mathcomp-ssreflect.2.6.0
git clone --depth 1 --branch 0.2.0 https://github.com/LLM4Rocq/rocq-mcp .rocq-mcp/src
uv venv --python 3.12 .rocq-mcp/venv
uv pip install --python .rocq-mcp/venv/bin/python ./.rocq-mcp/src
```

Build with `opam exec --switch=type-infer -- dune build`. The `rocq` MCP server (`.mcp.json` for Claude Code, `.codex/config.toml` for Codex) runs rocq-mcp in that switch: read proof goals with `rocq_start`, `rocq_check`, and `rocq_step_multi` instead of guessing tactics, then confirm with `dune build`. Dune in that switch rewrites the formatting of `coq-type-infer.opam`; do not commit that diff on its own.

## Proof style

Proofs use SSReflect tactics only. The one exception is `eauto` together with the `Hint` declarations it relies on. Do not use `inversion`, `destruct`, `induction`, `intros`, `subst`, `f_equal`, `congruence`, `eexists`, `repeat`, or Coq's built-in `case (t)`. Invert `typed` and `cbv` derivations with `typed_inv` (`Typing.v`) and `cbv_inv` (`Term.v`). Both state their conclusion as a `match` on the term, so `/=` reduces it to the case for the term's constructor. When a proof needs a new shape, add an inversion or derived lemma; do not add premises to the typing rules. Make a lemma's arguments implicit (`{M G t T}`, or `forall {…}` when they follow the colon) when a later hypothesis determines them, so that call sites read `typed_open Ht`. The typing rules bind their arguments in braces; only the parameter `M` stays explicit, so a proof that must choose an argument names it after `M`, as in `typed_app _ (T1 := T)`. Apply induction hypotheses as views (`move: H => /IHt [ … ]`) instead of spelling their arguments out as `_`. In intro patterns, name only what the script refers to by name and write `?` for the rest. Put each branch's intros into the branching tactic's `[ … | … ]` pattern instead of starting its bullet with `move =>`.

`typing_sound`, `typing_fv` and `typing_complete` prove each case of their induction as a separate lemma. A `Notation` names the statement for one term (`sound_at t`, `fv_at t`, `complete_at t`). Each lemma binds every induction hypothesis right after its subterm, in the order `elim` produces them, as in `typing_sound_app t1 (IHt1 : sound_at t1) t2 (IHt2 : sound_at t2) : sound_at (trm_app t1 t2)`. The theorem then only dispatches, with `elim: t; [ exact: typing_sound_unit | … ]`. Use a notation, not a `Definition`: the induction hypotheses then match syntactically, and no proof has to unfold it. A new term constructor adds one case lemma per theorem and one entry to each dispatch. Keep `typing_sound` and `typing_fv` separate, although their cases analyse `typing` alike: they have different premises and neither proof uses the other, so one theorem stating both would be a conjunction with no reason but sharing the case analysis.

Unification is proved once, on MathComp's `GenTree.tree nat`, in `theories/Unify.v`: leaves are unification variables and node labels are function symbols. `theories/Types.v` embeds `typ` with `tree_of_typ` and `typ_of_tree` and derives `typ_unify_sound`, `typ_unify_complete` and `typ_fv_unify` from the tree versions. A node label numbers a head symbol other than a variable: 0 for `typ_unit`, 1 for `typ_ref`, 2 for `typ_arrow`. To add a type constructor, give it the next number in `tree_of_typ` and `typ_of_node` and extend the case pattern of `typ_subst_typ_of_node`. The unification proofs stay unchanged; `theories/TypeScheme.v` needs the constructor too (see below). Should a head symbol ever carry data, encode it into `nat` by hand, linearly; do not `pickle` it through MathComp's instances for sums or pairs (such as `nat + nat`): they go through `CodeSeq`, whose codes grow doubly exponentially, and from the sixth constructor on, conversion on a label no longer finishes. Keep `typ_of_tree` total, sending ill-formed nodes to `typ_unit`, so that it commutes with every substitution.

Monotypes and type schemes are separate inductives. `typ` (`Types.v`) has free variables only, so unification never meets a bound variable and no typing rule needs a closedness premise. `type_scheme` (`TypeScheme.v`) has free (`tysch_fvar`) and bound (`tysch_bvar`) variables; its constructors, functions and lemmas take the prefix `tysch_`. Environments hold type schemes and store typings hold monotypes. `tysch_of_typ` embeds a monotype, `tysch_open s` instantiates the bound variables with monotypes, and `typ_gen L` generalizes the variables outside `L`. A type constructor therefore appears in both inductives, and in `tysch_of_typ`, `tysch_fv`, `tysch_bv`, `tysch_bv_neg`, `tysch_subst`, `tysch_open` and `typ_gen`, and in `typ_fv_neg`. Do not merge the two into one type parameterized by its variables (such as `typ (nat + nat)`): the parameter only restricts the leaves, which does not extend to rank-2 polymorphism or other scheme-only structure.

Algorithm W threads the list `V` of type variables in use. Fresh variables come from `gensym` (`theories/Gensym.v`), which picks one variable outside `V`, and `instantiate` (`theories/TypeScheme.v`), which renames the bound variables of a type scheme to variables outside `V`. As with `typ_unify`, the proofs in `Infer.v` use them only through their specifications: `gensym_fresh`, with `gensym_sub` and `gensym_neq` derived from it, and `instantiate_complete`, which is stated as `typ_unify_complete` is; never unfold `gensym` or `instantiate` there. Soundness needs neither, since a renaming always gives an instance. The proofs never compute with variable numbers: for a polymorphic `let`, completeness instantiates the scheme with `instantiate`, which `typed_open` (`Typing.v`, proved with `instantiate_fresh` and `instantiate_complete`) allows since every instance of a cofinitely quantified scheme is typed, and maps it back with `instantiate_complete`. The arithmetic for picking fresh variables (`maximum`, `fresh_notin`) lives in `Gensym.v`. Keep one implementation of `gensym` and `instantiate`: efficiency belongs to a separate verification of Algorithm J, not to a second implementation of Algorithm W.

`let` follows Garrigue's relaxed value restriction ("Relaxing the Value Restriction", FLOPS 2004), whose two rules are `typed_let_poly` and `typed_let_cov`. `typed_let_poly` generalizes a value. `typed_let_cov` generalizes any term at the bound variables outside dangerous positions. `tysch_bv_neg` and `typ_fv_neg` give the dangerous positions as Garrigue's Figure 2 does: under `ref`, or anywhere to the left of an arrow, even under double negation. Keep that definition. Precise polarity would type more programs but loses principal types, and W would then be incomplete. W generalizes a term other than a value outside the environment and `typ_fv_neg` (Garrigue's CovClose). Completeness relies on substitution keeping dangerous variables dangerous (`typ_fv_neg_subst`).

The relaxed system lacks subject reduction. `TypeSafety.v` therefore translates it into an internal system with progress and preservation:
- types and schemes with a bottom type (`btyp`, `bsch`);
- structural subtyping `sub` with subsumption;
- the plain value restriction.

A `typed_let_cov` becomes a monomorphic `let` at the instance at the bottom type, which `sub_open_bot` puts below every instance. The bottom type and the internal system stay in `TypeSafety.v`, outside the specification. A new type constructor also goes into `btyp`, `bsch` and their functions, and into `sub` with its variance.

## Upgrade boundaries

The historical Coq 8.8–8.12 matrix was used for the initial CI port. The dependency-only upgrade targets Coq 8.16, 8.18–8.19 and MathComp 1.19 without changes to `theories/*.v`. Coq 8.17 is excluded for now because its tested release failed on the deprecated instance locality diagnostic.

Coq 8.20 no longer infers typeclass arguments of lemmas named in `auto`/`eauto using` clauses ([coq/coq#18909](https://github.com/coq/coq/pull/18909)). Do not name lemmas that take `Rename`/`Subst` instances in `eauto using`; apply them explicitly with `exact:`, as `theories/Term.v` does.

MathComp 2 declares structures with Hierarchy Builder: `theories/Types.v` registers `typ` as an `eqType` via `HB.instance Definition _ := hasDecEq.Build typ typ_eqP`; use that form, not the removed `EqMixin`/`EqType`, for new instances.

The Rocq 9 upgrade dropped Coq 8.x and MathComp 2.2. Rocq 9 no longer loads `PeanoNat` and friends in the prelude: prefer MathComp or Corelib (`From Corelib Require Import Program.Tactics` supplies the `Program` obligation tactic) and import Stdlib explicitly only where needed (`From Stdlib Require Wf_nat`). Import MathComp as `From mathcomp Require Import boot`; `all_ssreflect` and `all_boot` are deprecated in 2.6.0. MathComp 2.4 stopped setting `SsrOldRewriteGoalsOrder` globally, so `Unify.v`, `Types.v`, `TypeScheme.v`, `Typing.v`, `TypeSafety.v`, and `Infer.v` set it locally because their intro patterns assume the main goal comes before rewrite side conditions; keep it in those files.

The MathComp images for Rocq 9.0–9.2 ship Dune 3.17, which has no `rocq` mode, and none of them installs `coqc`/`coqdep`. The package therefore keeps `(using coq 0.2)` and depends on the `coq-core` compatibility package, which `scripts/verify.sh` downloads and installs at verification time, the one dependency the images do not bundle. Move to Dune's `rocq` mode (Dune 3.21+) and drop `coq-core` once every tested image ships a new enough Dune.

Keep CI green at each step and update dependency constraints, the pinned verification image, and the generated opam metadata together.
