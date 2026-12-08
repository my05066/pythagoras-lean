# The Pythagorean Theorem in Lean 4

A Lean 4 proof of the Pythagorean theorem that compiles with no errors, no
`sorry`, and no new axioms, plus a plain-English walkthrough and a beginner
introduction to Lean.

## How to check it

- Lean version: 4.36.0 (see `lean-toolchain`)
- Mathlib version: v4.36.0 (see `lakefile.toml` / `lake-manifest.json`)
- Exact commands:

```sh
lake exe cache get   # download prebuilt Mathlib (only needed once)
lake build           # builds the project; the proof is checked by the kernel
```

`lake build` must finish with no errors. The two `#print axioms` lines at the
end of `Pythagoras/Basic.lean` print the axioms each theorem depends on: only
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No new
axioms are introduced, and there is no `sorry` anywhere in the file.

## The proof, step by step

The file `Pythagoras/Basic.lean` contains three items.

### 1. `pythagoras`: the theorem in vector form

```lean
theorem pythagoras {u v : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪u, v⟫_ℝ = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2
```

In words: let `u` and `v` be vectors in the plane. If they are
perpendicular, then the squared length of their sum equals the sum of their
squared lengths. This is `a^2 + b^2 = c^2` with a different costume on:

- `u` and `v` are the two legs of the right triangle. They meet at the right
  angle.
- `u + v` is the hypotenuse: walk along `u`, then along `v`, and you end up
  at the far corner, exactly where the hypotenuse goes.
- `⟪u, v⟫_ℝ = 0` is the hypothesis `h`. The symbol `⟪u, v⟫` is the inner
  product (the dot product). For real vectors it is zero exactly when the
  vectors are perpendicular, so `h` is just the formal way of saying "the
  legs meet at 90 degrees".
- `‖u‖` is the length (norm) of `u`, so `‖u‖ ^ 2` is the squared leg length.

The proof itself is two lines:

```lean
  rw [norm_add_sq_real, h]
  ring
```

Line 1: `rw [norm_add_sq_real, h]`. The Mathlib lemma `norm_add_sq_real`
says that for any two vectors in a real inner product space,

```text
‖u + v‖^2 = ‖u‖^2 + 2 * ⟪u, v⟫ + ‖v‖^2
```

This is the key algebraic fact: squaring a sum produces a cross term. Then
`h` rewrites `⟪u, v⟫` to `0`, so the cross term becomes `2 * 0`.

Line 2: `ring`. After the rewrite, the goal is
`‖u‖^2 + 2 * 0 + ‖v‖^2 = ‖u‖^2 + ‖v‖^2`, which is plain algebra. The `ring`
tactic closes goals that follow from the rules of arithmetic alone.

Why is this a real proof and not a restatement? `norm_add_sq_real` is a
general identity about inner products, not the Pythagorean theorem. The
theorem is the observation that perpendicularity kills the cross term, which
is exactly the geometric content of Pythagoras: the hypotenuse squared equals
the sum of the legs squared *because* the legs are perpendicular.

### 2. A concrete check: the 3-4-5 triangle

```lean
example : ‖vec 3 4‖ = 5
```

The vector `(3, 4)` has length `5`. The helper `vec x y` builds the
coordinate vector `(x, y)` in the plane (see the note in the file: a
coordinate vector is built through the equivalence `WithLp.equiv`, because
`EuclideanSpace` is a type synonym for functions). The proof unfolds the
definition of the norm in coordinates (`EuclideanSpace.norm_eq`: the norm is
the square root of the sum of the squared coordinates), adds the two
coordinates (`Fin.sum_univ_two`: a sum over two indices is just the sum of
the two terms), and lets `norm_num` compute `sqrt(9 + 16) = sqrt(25) = 5`
(with `Real.sqrt_eq_cases` handling the square root). This is the schoolbook
example, verified by the machine.

### 3. `pythagoras_coords`: the theorem in coordinates

```lean
theorem pythagoras_coords (a b : ℝ) :
    ‖vec a 0 + vec 0 b‖ ^ 2 = a ^ 2 + b ^ 2
```

This is the same theorem with the right angle placed at the origin: one leg
lies on the x-axis with length `a`, the other on the y-axis with length `b`.
The proof has three steps:

1. `hperp`: the legs are perpendicular. Their inner product is the sum over
   coordinates (`PiLp.inner_apply`), which is `a * 0 + 0 * b = 0`, and `simp`
   computes it directly.
2. `rw [pythagoras hperp]`: apply the vector theorem, reducing the goal to
   showing the two leg lengths are `a^2` and `b^2`.
3. `h1` and `h2`: each leg length is computed from the coordinate definition
   of the norm. For example, `‖vec a 0‖^2 = (sqrt(a^2 + 0))^2 = a^2`, where
   `Real.sq_sqrt` cancels the square root against the square.

## How Lean works: a beginner explanation

Lean 4 is a *proof assistant*: a programming language in which you can write
both ordinary programs and mathematical proofs, and a *kernel* (a small,
trusted checker inside Lean) verifies every proof you write. If Lean accepts
your proof, the statement is true, with the same certainty as the logic Lean
is built on. Nothing is taken on trust from the person who wrote the proof.

The pieces:

- **Types and propositions.** In Lean, every value has a type: `5` has type
  `ℕ` (a natural number), `a` above has type `ℝ` (a real number). A
  mathematical statement such as `‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2` is also
  a type: the type of *proofs* of that statement. To prove a statement is to
  produce a value of its type. This is called "propositions as types", and it
  is why the same language can do programming and proving.
- **Tactics.** A proof in Lean is usually written as a sequence of tactics,
  small commands that transform the goal. `rw` rewrites the goal using an
  equation (here, the expansion of a squared sum). `simp` simplifies using a
  database of basic facts. `ring` solves goals that are pure algebra.
  `norm_num` computes with numbers. Each tactic is checked by the kernel, so
  a tactic can never smuggle in a false step.
- **The kernel.** After the tactics run, Lean's kernel re-checks the whole
  proof from scratch, independently of the tactics. The kernel is deliberately
  small, so it is easy to audit. This is what "compiles with no errors"
  means: the kernel has verified the proof.
- **Mathlib.** Mathlib is the community library of formalized mathematics
  for Lean 4: hundreds of thousands of theorems, from basic algebra to
  advanced topics, all checked by the same kernel. This project uses it for
  the definitions of real inner product spaces (`EuclideanSpace`,
  `⟪u, v⟫_ℝ`), norms, and lemmas such as `norm_add_sq_real`.
- **`sorry` and axioms.** `sorry` is Lean's placeholder: it lets a proof
  "compile" while admitting the statement is unproven. This project contains
  no `sorry`. An *axiom* is a statement accepted without proof; Lean's
  standard axioms are `propext`, `Classical.choice`, and `Quot.sound`, which
  are part of Lean's logic itself. `#print axioms pythagoras` shows that the
  proof depends on nothing else.

## Where Lean is used beyond this

- **Research mathematics formalization.** Projects such as the formalization
  of the proof of Fermat's Last Theorem and the Liquid Tensor Experiment use
  Lean to check long, intricate arguments that are hard for humans to verify
  by hand.
- **Verifying software and hardware.** Lean can state what a program or a
  circuit is supposed to do and prove that it does it, catching bugs that
  testing can miss. Its dependent type system is used for verified systems
  code and for hardware descriptions.
- **Cryptography.** Cryptographic protocols are specified and proved correct
  in Lean, so that security arguments rest on checked proofs rather than on
  informal reasoning.
- **AI theorem proving.** Lean's precise, checkable statements make it a
  standard benchmark for AI systems that try to prove theorems: a proof is
  either accepted by the kernel or it is not, so progress is measurable.
- **Teaching.** Because Lean gives instant feedback on every step, it is used
  in university courses to teach logic and proof: a student knows immediately
  whether an argument is valid, and the machine points at the exact step that
  fails.

## Files

- `Pythagoras/Basic.lean` - the proof (theorems `pythagoras` and
  `pythagoras_coords`, plus the 3-4-5 example)
- `Pythagoras.lean` - the library root, which imports `Pythagoras.Basic`
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` - project setup
  (Lean 4.36.0, Mathlib v4.36.0)
