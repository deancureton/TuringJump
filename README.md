# Definability of the Turing jump

This repository contains a Lean 4 formalization of the main theorem of Shore and
Slaman's [*Defining the Turing Jump*](https://math.berkeley.edu/~slaman/papers/jump.pdf).
The theorem establishes parameter-free definability of the Turing jump in the
partial order of classical Turing degrees.

The main result constructs one first-order formula using only order and
equality that holds of degrees `a` and `b` exactly when `b = a′`, where `a′`
is the degree of the halting problem relative to `a`. Its quantifiers range over
all classical set degrees. The final theorem has no additional forcing, model,
representation, or automorphism-invariance hypothesis.

See `shore_slaman_jump_definable` and the fixed-formula correctness theorem
`realize_shoreSlamanJumpFormula` in
[`ShoreSlaman.lean`](TuringJump/OrderLanguage/ShoreSlaman.lean).

## What's proved

- The [jump respects Turing reducibility](TuringJump/Computability/Jump.lean),
  making it well-defined on equivalence classes of set oracles.
- [Relative jump inversion](TuringJump/Inversion/Degree.lean) realizes every
  degree above `a′` as the jump of a degree above `a`. Iterating the construction
  gives double-jump inversion.
- The [order characterization](TuringJump/Degrees/JumpCharacterization.lean)
  identifies `a′` as the greatest degree `b` such that `b ⊔ g ≠ g″` for every
  `g ≥ a`. Here `⊔` is the least upper bound and `g″` is the double jump.
- Every automorphism of the degree ordering
  [preserves the double jump](TuringJump/Coding/Automorphisms/DoubleJumpInvariance.lean).
  The proof constructs programs representing the automorphism and its inverse
  on suitable Cohen-generic oracles.
- A fixed [pure-order formula defines the double jump](TuringJump/OrderLanguage/DoubleJumpAssignmentCorrectness.lean).
  Substituting it into the order characterization gives the formula defining
  the single jump.

These results concern [classical set degrees](TuringJump/Degrees/Classical.lean):
subsets of the natural numbers modulo mutual reducibility of their characteristic
oracles. Computation uses Mathlib's inductive oracle-recursion calculus.

## Built on

- [Shore–Slaman, *Defining the Turing Jump*](https://math.berkeley.edu/~slaman/papers/jump.pdf)
  (1999): the jump-definability theorem and forcing construction.
- [Slaman–Woodin, *Definability in Degree Structures*](https://math.berkeley.edu/~slaman/talks/sw.pdf)
  (draft dated 21 July 2005): coding and representation constructions.
- [Mathlib](https://github.com/leanprover-community/mathlib4): the computability,
  order, and model-theoretic foundations.

## Build

```sh
lake exe cache get
lake build
```

The development targets Lean 4.36.0. The [review record](formalization.yaml)
specifies the revision and scope of the build, axiom audits, and local
Comparator verification.

Use `import TuringJump` for the main interface, or
`import TuringJump.Foundations` for the oracle-computation and jump APIs.

## Documents

[Formalization and review record](formalization.yaml) ·
[Challenge statement](TuringJumpSubmission/Challenge.lean) ·
[Solution entry point](TuringJumpSubmission/Solution.lean)

This work was done by Dean Cureton, Anish Lakkapragada, Owen Parks, and Manasseh Ahmed as a side project at the Caltech Mathathon.

Licensed under [Apache-2.0](LICENSE).
