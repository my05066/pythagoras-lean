import Mathlib

open RealInnerProductSpace

/-- The Pythagorean theorem, in vector form.

If `u` and `v` are perpendicular vectors in the plane (their inner product is
zero), then the squared length of the hypotenuse `u + v` equals the sum of the
squared lengths of the legs `u` and `v`.

This is the statement a high-school student knows as `a^2 + b^2 = c^2`: take
`u` and `v` to be the two legs meeting at the right angle, and `u + v` is the
hypotenuse. Perpendicular means the inner product `⟪u, v⟫` is zero, which is
the vector version of "the legs meet at 90 degrees".
-/
theorem pythagoras {u v : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪u, v⟫_ℝ = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  -- Expand the squared norm of the sum. Mathlib's `norm_add_sq_real` says
  -- `‖u + v‖^2 = ‖u‖^2 + 2 * ⟪u, v⟫ + ‖v‖^2` for real inner product spaces.
  rw [norm_add_sq_real, h]
  -- With `⟪u, v⟫ = 0` the middle term `2 * 0` vanishes; `ring` finishes the
  -- remaining algebra `‖u‖^2 + 0 + ‖v‖^2 = ‖u‖^2 + ‖v‖^2`.
  ring

/-- The classic 3-4-5 triangle, as a concrete check of `pythagoras`.

The vector `(3, 4)` is the sum of the perpendicular legs `(3, 0)` and
`(0, 4)`, so its length is `5`, because `3^2 + 4^2 = 25 = 5^2`.
-/
example : ‖(![3, 4] : EuclideanSpace ℝ (Fin 2))‖ = 5 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_fin_one]
  norm_num

/-- The Pythagorean theorem in coordinates, the form closest to high school.

Put the right angle at the origin, one leg on the x-axis with length `a` and
the other on the y-axis with length `b`. The hypotenuse is the vector
`(a, 0) + (0, b)`, and its squared length is `a^2 + b^2`.
-/
theorem pythagoras_coords (a b : ℝ) :
    ‖(![a, 0] : EuclideanSpace ℝ (Fin 2)) + ![0, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  -- The two legs are perpendicular: their inner product is `a * 0 + 0 * b`.
  have hperp : ⟪(![a, 0] : EuclideanSpace ℝ (Fin 2)), ![0, b]⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_eq, Fin.sum_univ_two]
  -- Apply the vector Pythagorean theorem, then compute the two leg lengths.
  rw [pythagoras hperp]
  have h1 : ‖(![a, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one]
    rw [Real.sq_sqrt (by positivity)]
    simp
  have h2 : ‖(![0, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = b ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one]
    rw [Real.sq_sqrt (by positivity)]
    simp
  rw [h1, h2]

-- The proofs use no new axioms: only Lean's standard axioms appear below.
-- They print when the file is checked with `lake build`.
#print axioms pythagoras
#print axioms pythagoras_coords
