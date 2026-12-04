Graded fork (branch `graded`)
=============================

This branch adds grades to the syntax, as data, for the CIC/graded type theory project
(see `REDESIGN.md` in the project's `cic-briefing/grade-rocq/` folder). Stage R1 of that plan:

- `grade := nat`. `tProd g A B`, `tLambda g A t`, `tApp g f a`, `tSig g A B`, `tPair g A B a b` and
  `tNatElim gp gq P hz hs n` carry grades. `elimSuccHypTy gp gq P` is `Π^gp ℕ. P →^gq P[S x]`, so the two
  grades of the eliminator are the grades of the successor case's binders.
- Typing uses grades only as data: every rule uses the same grade on both sides, and constructor
  conversions (`Π^p A B ≅ Π^q A' B'`, `λ`, application, `Σ`, pairs, `natrec`) need equal grades. Untyped
  reduction ignores grades.
- The logical relation carries the grade (field `grd` of the Π/Σ packs). Injectivity of type
  constructors gives grade equality (`prod_ty_inj_grade`, `sig_ty_inj_grade`, `prod_tm_inj_grade`,
  `sig_tm_inj_grade`), and canonical forms carry their type's grade (`lam_ty_grade`, `pair_ty_grade`,
  `lam_conv_grade`, `pair_conv_grade`).
- The algorithms (typed and untyped conversion, bidirectional typing) compare grades with
  `grade_eqb` (`Checkers/Functions.v`). Soundness, negative soundness, completeness and termination of
  the checkers are proved again; `Decidability.check` is "Closed under the global context".
- `Execution.v` has examples: a pair, `natrec`, a large elimination, and rejection of grade mismatches
  (in a λ, in an application, and in conversion of Π types).

Stage R3 (usage):

- `tFst g p` and `tSnd g p` carry grades too; typing asks them to equal the Σ grade, and the checkers
  compare them (`Execution.v`: `fst_grade_mismatch_rejected`).
- `Graded/Usage.v`: a usage judgment `usage R decode γ t` on raw terms (G4 style), parameterised by a
  modality `R` (`Graded/Modality.v`) and `decode : grade -> M R`. Constants have usage 0, type formers
  add their parts, annotations are not counted; strong pairs use G4's meet rule (`p·γ ∧ δ`, `fst^p` needs
  `p ≤ 1`). Generation, renaming (`usage_ren`) and substitution (`usage_subst`, `usage_subst1`) lemmas.
- `Graded/UsageSR.v`: `usage_sr` (if `Γ ⊢ t : A`, `γ ▸ t` and `t ⤳* u` then `γ ▸ u`), closed under the
  global context.

Stage R4 (erasure):

- `Graded/Target.v`: an untyped call-by-name target calculus with natural numbers, pairs and `terased`;
  weak-head evaluation and evaluation to numerals (`tevaln`).
- `Graded/Erasure.v`: `ext` keeps computational content; arguments whose grade lies in E become
  `terased`, as do types and `emptyrec`; `refl` becomes `tzero` and `J` forces its proof and continues
  with its `refl` case. `ext_subst` commutes with substitution.
- `Graded/ErasureRel.v`: a logical relation between source terms and target terms over a fixed context
  (open terms), at two universe levels; determinism, invariance under conversion, closure under
  expansion of the source and of the target. `Graded/ErasureTotal.v`: every well-formed type has a
  relation (by induction on the reducibility relation).
- `Graded/ErasureFund.v`: the fundamental lemma (`fundamental`) and `erasure_sound_closed` (a closed
  term of type ℕ and its erasure evaluate to the same numeral) and `erasure_sound_open` (the same for an
  open term whose variables all have erased grades, with `terased` for each free variable; no
  consistency assumption, because eliminators count their scrutinee). Both are closed under the global
  context.

Stage R5 (counting):

- `Graded/Count.v`: the free variables of a target term are labels; forcing a label in head position
  steps to its binding and records it in a trace (`cstep`, `cevaln`). Budgets are label vectors,
  compared up to a slack in E (`ub`, `sub`); the laws needed beyond the modality are `CountLaws`.
- `Graded/CountRel.v`, `Graded/CountTotal.v`: a relation between a source term, a target term and a
  budget; at ℕ the target's trace must fit the budget.
- `Graded/CountFund.v`: the fundamental lemma (`cfundamental`) and `count_sound`: a program `t : ℕ` in
  `Γ`, closed by `σ`, evaluates to a numeral `k`; the labelled evaluation of `ext t` (labels bound to
  `ext (σ x)`) reaches `k` with a trace `tr`, and `γ x ≤ cnt tr x + e` with `e ∈ E` for every `x`.
- `Graded/Five.v`, `IntExt.v`, `IntRT.v`, `Frac.v`: grade structures, copied from the earlier
  development. `Graded/CountInst.v`, `Graded/CountRT.v`: what `count_sound` says for each; with the
  phase-split intervals (`count_sound_rt`) the count of every variable lies in the runtime interval of
  its grade, both ends.
- `Graded/CountExamples.v`: terms with no usage at all (a linear variable used twice, a ghost variable
  used at runtime, interval contracts broken from below and above), an accepted one, and `exact_count`
  (a variable of grade [1,1] is forced exactly once). All closed under the global context.

Build: Rocq 9.2.0, with Equations 1.3.2 for Rocq 9.2 (git `80195d4`), smpl (git `36b1446`, tag v9.0) and
coq-partialfun (git `a75b3bd`) built from source; `coq-partialfun/` is a checkout used by `Makefile.rocq`
(`-R coq-partialfun/theories PartialFun`). `make -f Makefile.rocq -j3`.

Presentation
=======

This repository contains an extensive formalisation of a dependent type theory (MLT with one universe and a number of type formers: Π, Σ, ℕ, Id). It contains:
- a proof by logical relations, inspired by the approach of [Abel et al.]((https://github.com/mr-ohman/logrel-mltt/)) (described in [*Decidability of conversion for Type Theory in Type Theory*, 2018](https://dl.acm.org/doi/10.1145/3158111)), and ideas by [Loïc Pujet](https://github.com/loic-p/logrel-mltt) on removing induction-recursion from it;
- a formalisation of multiple conversion-checking algorithms (type-directed and term-directed)
  and a bidirectional type system, all fully verified.

Parts of the formalisation has been described in the following papers:
- [*Martin-Löf à la Coq*](https://dl.acm.org/doi/10.1145/3636501.3636951) presents the core of the project;
- [*What does it take to certify conversion?*](https://arxiv.org/abs/2502.15500) focuses more on the verification of the properties of the algorithms, including the term-directed one.

The project has also been used as a base for the following work:
- [*Definitional Functoriality for Dependent (Sub)Types*](https://hal.science/hal-04160858v3), which extends the type system with lists and a definitionally functorial map operator (with applications to subtyping for dependent types);
- [*“Upon This Quote I Will Build My Church Thesis”*](https://dl.acm.org/doi/10.1145/3661814.3662070), which extends the type system with primitives for quoting;
- [*Continuity in Type Theory*, Chapter 4](https://theses.hal.science/tel-04617881v1), which extends the system with sheaf-like conditions to obtain continuity properties.

Building
===========

The project builds with Coq version `8.20.0`, and depends on the [`smpl`](https://github.com/uds-psl/smpl/) and [Equations](https://github.com/mattam82/Coq-Equations/) libraries.
If you already have an opam set-up, dependencies can be installed by simply using `opam install . --deps-only`.

Once the dependencies have been installed, you can simply issue `make` in the root folder to
build the whole development.

The `make depgraph` recipe can be used to generate the [dependency graph](https://coqhott.github.io/logrel-coq/dependency_graph.png).

The project uses the [AutoSubst](https://github.com/uds-psl/autosubst-ocaml) tool to generate syntax-related boilerplate, although it is not necessary to install it to build the project (see below for how to use it).

Browsing the development
==================

The development, rendered using `coqdoc`, can be [browsed online](https://coqhott.github.io/logrel-coq/). A dependency graph for the project is available [here](https://coqhott.github.io/logrel-coq/dependency_graph.png).

Syntax regeneration
====================

For simplicity, we include the syntax file (`Ast.v`) generated using [AutoSubst](https://github.com/uds-psl/autosubst-ocaml).

It can be re-generated using the `make autosubst` recipe, once `autosubst-ocaml` (version `>= 1.1`) has been installed.

Note that we include modified versions of the `core` and `unscoped` files, which fix their dependencies, so one should pass the `-no-static` option to `AutoSubst` to avoid overwriting them.

Getting started with using the development
=================

A few things to get accustomed to if you want to use the development.

Notations and refolding
-----------

In a style somewhat similar to the [Math Classes](https://math-classes.github.io/) project,
generic notations for typing, conversion, renaming, etc. are implemented using type-classes.
While some care has been taken to try and respect the abstractions on which the notations are
based, they might still be broken by carefree reduction performed by tactics. In this case,
the `refold` tactic can be used, as the name suggests, to refold all lost notations.

Induction principles
----------

The development relies on large, mutually-defined inductive relations. To make proofs by induction
more tractable, functions `XXXInductionConcl` are provided. These take the predicates
to be mutually proven, and construct the type of the conclusion of a proof by mutual induction.
Thus, a typical induction proof looks like the following:

``` coq-lang
Section Foo.

Let P := … .
…

Theorem Foo : XXXInductionConcl P … .
Proof.
  apply XXXInduction.

End Section.
```
The names of the arguments printed when querying `About XXXInductionConcl` should make it clear
to which mutually-defined relation each predicate corresponds.

[Utils]: ./theories/Utils.v
[BasicAst]: ./theories/BasicAst.v
[Context]: ./theories/Context.v
[AutoSubst/]: ./theories/AutoSubst/
[AutoSubst/Extra]: ./theories/AutoSubst/Extra.v
[Notations]: ./theories/Notations.v
[Automation]: ./theories/Automation.v
[NormalForms]: ./theories/NormalForms.v
[UntypedReduction]: ./theories/UntypedReduction.v
[GenericTyping]: ./theories/GenericTyping.v
[DeclarativeTyping]: ./theories/DeclarativeTyping.v
[Properties]: ./theories/Properties.v
[DeclarativeInstance]: ./theories/DeclarativeInstance.v
[LogicalRelation]: ./theories/LogicalRelation.v
[Induction]: ./theories/LogicalRelation/Induction.v
[Escape]: ./theories/Escape.v
[Reflexivity]: ./theories/Reflexivity.v
[Irrelevance]: ./theories/Irrelevance.v
[ShapeView]: ./theories/ShapeView.v
[Positivity.v]: ./theories/Positivity.v
[Weakening]: ./theories/Weakening.v
[Substitution]: ./theories/Substitution.v
[AlgorithmicTyping]: ./theories/AlgorithmicTyping.v
[AlgorithmicConvProperties]: ./theories/AlgorithmicConvProperties.v
[AlgorithmicTypingProperties]: ./theories/AlgorithmicTypingProperties.v
[LogRelConsequences]: ./theories/LogRelConsequences.v
[BundledAlgorithmicTyping]: ./theories/BundledAlgorithmicTyping.v

[autosubst-ocaml]: https://github.com/uds-psl/autosubst-ocaml
[Positivity.agda]: ./theories/Positivity.agda
