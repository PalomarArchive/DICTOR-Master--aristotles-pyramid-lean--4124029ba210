module

public import Mathlib

@[expose] public section

/-!
# Record 078 (paper #77, "Face to Face"), Table 1: the five face pyramids, exactly

Each face pyramid has its apex at the centre `0` of its Platonic solid; one base face is given by exact corners
(`√5` written `s` in the proofs, `s² = 5`). For each pyramid we prove, as statements about real numbers:

* the cosine of the apex angle of a side face (`apexCos`);
* the base-edge dihedral angle (`dihedral P Q R 0`: along the base edge `PQ`, between the base, through another
  base corner `R`, and the side face, through the apex `0`);
* the side-edge dihedral angle (`dihedral 0 P Q Q'`: along the side edge `0P`, between the two side faces through the
  base corners `Q`, `Q'` next to `P`);
* the ratio (side edge / base edge)² where Table 1 gives it.

The dihedral angle along a line `PQ` between the half-planes through `R` and `S` is the angle between the parts of
`R − P` and `S − P` perpendicular to `Q − P` (`perp`, scaled by `|Q − P|²`, which does not change the angle).

Table 1's values: α = arccos(1/3), θD = arccos(−1/√5), θI = arccos(−√5/3).

With Claude (Anthropic).
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Rec078

open Real

/-- Points and vectors of space. -/
abbrev V3 := Fin 3 → ℝ

/-- The dot product. -/
def dot (u w : V3) : ℝ := u 0 * w 0 + u 1 * w 1 + u 2 * w 2

/-- The part of `V − P` perpendicular to `Q − P`, times `|Q − P|²`. -/
def perp (P Q V : V3) : V3 := fun i =>
  dot (Q - P) (Q - P) * (V i - P i) - dot (V - P) (Q - P) * (Q i - P i)

/-- The angle between two vectors. -/
noncomputable def ang (u w : V3) : ℝ := arccos (dot u w / (√(dot u u) * √(dot w w)))

/-- The dihedral angle along the line `PQ` between the half-planes through `R` and through `S`. -/
noncomputable def dihedral (P Q R S : V3) : ℝ := ang (perp P Q R) (perp P Q S)

/-- The cosine of the angle at the apex `0` of the triangle `0 P Q`. -/
noncomputable def apexCos (P Q : V3) : ℝ := dot P Q / (√(dot P P) * √(dot Q Q))

/-- The squared distance. -/
def d2 (P Q : V3) : ℝ := dot (P - Q) (P - Q)

/-! ### The angle from three exact dot products -/

lemma ratio_eq {x yy zz c : ℝ} (hy : 0 < yy) (hz : 0 < zz) (hs : 0 ≤ c * x)
    (h : x ^ 2 = c ^ 2 * (yy * zz)) : x / (√yy * √zz) = c := by
  rw [← Real.sqrt_mul hy.le zz]
  have hp : 0 < yy * zz := mul_pos hy hz
  have hm0 : 0 < √(yy * zz) := Real.sqrt_pos.2 hp
  have hm2 : √(yy * zz) ^ 2 = yy * zz := Real.sq_sqrt hp.le
  set m := √(yy * zz)
  rw [div_eq_iff hm0.ne']
  have hf : (x - c * m) * (x + c * m) = 0 := by rw [← hm2] at h; linear_combination h
  rcases mul_eq_zero.1 hf with h1 | h1
  · linarith
  · have hx : x = -(c * m) := by linarith
    have hc2 : c ^ 2 * m ≤ 0 := by rw [hx] at hs; nlinarith
    have hc : c ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg c)
    have : c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hc
    subst this; simp at hx ⊢; linarith

lemma arccos_of {x yy zz c y : ℝ} (hy : 0 < yy) (hz : 0 < zz) (hs : 0 ≤ c * x)
    (h : x ^ 2 = c ^ 2 * (yy * zz)) (hc : cos y = c) (h0 : 0 ≤ y) (hπ : y ≤ π) :
    arccos (x / (√yy * √zz)) = y := by
  rw [ratio_eq hy hz hs h, ← hc, arccos_cos h0 hπ]

/-! ### Cosines of the target angles -/

lemma s5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma s5_pos : 0 < √5 := by positivity

lemma cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; ring

lemma cos_two_pi_div_five : cos (2 * π / 5) = (√5 - 1) / 4 := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five]
  nlinarith [s5_sq]

/-- `cos (α/2) = √(2/3)` with `α = arccos (1/3)`. -/
lemma cos_half_arccos (t : ℝ) (h1 : -1 ≤ t) (h2 : t ≤ 1) : cos (arccos t / 2) = √((1 + t) / 2) := by
  rw [cos_half (by linarith [arccos_nonneg t, pi_pos]) (arccos_le_pi t), cos_arccos h1 h2]

lemma cos_half_compl_arccos (t : ℝ) (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    cos ((π - arccos t) / 2) = √((1 - t) / 2) := by
  rw [show (π - arccos t) / 2 = π / 2 - arccos t / 2 by ring, cos_pi_div_two_sub,
    sin_half_eq_sqrt (arccos_nonneg t) (by linarith [arccos_le_pi t, pi_pos]), cos_arccos h1 h2]

lemma sq_sqrt' {q : ℝ} (h : 0 ≤ q) : √q ^ 2 = q := Real.sq_sqrt h

/-! ### Cube pyramid C: corners `(±1, ±1, ±1)`, base face `z = 1` (edge 2) -/

def cP : V3 := ![1, 1, 1]
def cQ : V3 := ![-1, 1, 1]
def cQ' : V3 := ![1, -1, 1]

theorem C_apexCos : apexCos cP cQ = 1 / 3 := by

  simp only [apexCos, dot, cP, cQ]; norm_num

theorem C_side_over_base : d2 cP 0 / d2 cP cQ = 3 / 4 := by simp [d2, dot, cP, cQ]; norm_num

theorem C_baseDihedral : dihedral cP cQ cQ' 0 = π / 4 := by
  unfold dihedral ang
  have hx : dot (perp cP cQ cQ') (perp cP cQ 0) = 32 := by simp [dot, perp, cP, cQ, cQ'] <;> norm_num
  have hy : dot (perp cP cQ cQ') (perp cP cQ cQ') = 64 := by simp [dot, perp, cP, cQ, cQ'] <;> norm_num
  have hz : dot (perp cP cQ 0) (perp cP cQ 0) = 32 := by simp [dot, perp, cP, cQ, cQ'] <;> norm_num
  rw [hx, hy, hz]
  exact arccos_of (c := √2 / 2) (by norm_num) (by norm_num) (by positivity) (by nlinarith [sq_sqrt' (show (0:ℝ) ≤ 2 by norm_num)]) cos_pi_div_four (by positivity) (by linarith [pi_pos])

theorem C_sideDihedral : dihedral 0 cP cQ cQ' = 2 * π / 3 := by
  unfold dihedral ang
  have hx : dot (perp 0 cP cQ) (perp 0 cP cQ') = -12 := by simp [dot, perp, cP, cQ, cQ'] <;> norm_num
  have hy : dot (perp 0 cP cQ) (perp 0 cP cQ) = 24 := by simp [dot, perp, cP, cQ, cQ'] <;> norm_num
  have hz : dot (perp 0 cP cQ') (perp 0 cP cQ') = 24 := by simp [dot, perp, cP, cQ, cQ'] <;> norm_num
  rw [hx, hy, hz]
  exact arccos_of (c := -1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cos_two_pi_div_three (by positivity) (by linarith [pi_pos])

/-! ### Tetrahedron pyramid T: corners `(1,1,1), (1,−1,−1), (−1,1,−1), (−1,−1,1)`, base the last three -/

def tP : V3 := ![1, -1, -1]
def tQ : V3 := ![-1, 1, -1]
def tQ' : V3 := ![-1, -1, 1]

theorem T_apexCos : apexCos tP tQ = -1 / 3 := by

  simp only [apexCos, dot, tP, tQ]; norm_num

theorem T_side_over_base : d2 tP 0 / d2 tP tQ = 3 / 8 := by simp [d2, dot, tP, tQ]; norm_num

theorem T_baseDihedral : dihedral tP tQ tQ' 0 = arccos (1 / 3) / 2 := by
  unfold dihedral ang
  have hx : dot (perp tP tQ tQ') (perp tP tQ 0) = 128 := by simp [dot, perp, tP, tQ, tQ'] <;> norm_num
  have hy : dot (perp tP tQ tQ') (perp tP tQ tQ') = 384 := by simp [dot, perp, tP, tQ, tQ'] <;> norm_num
  have hz : dot (perp tP tQ 0) (perp tP tQ 0) = 64 := by simp [dot, perp, tP, tQ, tQ'] <;> norm_num
  rw [hx, hy, hz]
  exact arccos_of (c := √((1 + 1 / 3) / 2)) (by norm_num) (by norm_num) (by positivity) (by rw [sq_sqrt' (by norm_num)]; norm_num) (cos_half_arccos _ (by norm_num) (by norm_num)) (by linarith [arccos_nonneg (1 / 3 : ℝ)]) (by linarith [arccos_le_pi (1 / 3 : ℝ), pi_pos])

theorem T_sideDihedral : dihedral 0 tP tQ tQ' = 2 * π / 3 := by
  unfold dihedral ang
  have hx : dot (perp 0 tP tQ) (perp 0 tP tQ') = -12 := by simp [dot, perp, tP, tQ, tQ'] <;> norm_num
  have hy : dot (perp 0 tP tQ) (perp 0 tP tQ) = 24 := by simp [dot, perp, tP, tQ, tQ'] <;> norm_num
  have hz : dot (perp 0 tP tQ') (perp 0 tP tQ') = 24 := by simp [dot, perp, tP, tQ, tQ'] <;> norm_num
  rw [hx, hy, hz]
  exact arccos_of (c := -1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cos_two_pi_div_three (by positivity) (by linarith [pi_pos])

/-! ### Octahedron pyramid O: corners `±eᵢ`, base `e₁, e₂, e₃` -/

def oP : V3 := ![1, 0, 0]
def oQ : V3 := ![0, 1, 0]
def oQ' : V3 := ![0, 0, 1]

theorem O_apexCos : apexCos oP oQ = 0 := by simp [apexCos, dot, oP, oQ]

theorem O_side_over_base : d2 oP 0 / d2 oP oQ = 1 / 2 := by simp [d2, dot, oP, oQ]; norm_num

theorem O_baseDihedral : dihedral oP oQ oQ' 0 = (π - arccos (1 / 3)) / 2 := by
  unfold dihedral ang
  have hx : dot (perp oP oQ oQ') (perp oP oQ 0) = 2 := by simp [dot, perp, oP, oQ, oQ'] <;> norm_num
  have hy : dot (perp oP oQ oQ') (perp oP oQ oQ') = 6 := by simp [dot, perp, oP, oQ, oQ'] <;> norm_num
  have hz : dot (perp oP oQ 0) (perp oP oQ 0) = 2 := by simp [dot, perp, oP, oQ, oQ'] <;> norm_num
  rw [hx, hy, hz]
  exact arccos_of (c := √((1 - 1 / 3) / 2)) (by norm_num) (by norm_num) (by positivity) (by rw [sq_sqrt' (by norm_num)]; norm_num) (cos_half_compl_arccos _ (by norm_num) (by norm_num)) (by linarith [arccos_le_pi (1 / 3 : ℝ)]) (by linarith [arccos_nonneg (1 / 3 : ℝ), pi_pos])

theorem O_sideDihedral : dihedral 0 oP oQ oQ' = π / 2 := by
  unfold dihedral ang
  have hx : dot (perp 0 oP oQ) (perp 0 oP oQ') = 0 := by simp [dot, perp, oP, oQ, oQ']
  have hy : dot (perp 0 oP oQ) (perp 0 oP oQ) = 1 := by simp [dot, perp, oP, oQ, oQ']
  have hz : dot (perp 0 oP oQ') (perp 0 oP oQ') = 1 := by simp [dot, perp, oP, oQ, oQ']
  rw [hx, hy, hz]
  exact arccos_of (c := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cos_pi_div_two (by positivity) (by linarith [pi_pos])

/-! ### Dodecahedron pyramid D: corners `(±1,±1,±1)`, `(0, ±1/φ, ±φ)` and cyclic, doubled (`s = √5`):
base pentagon `(1,1,1), (1/φ, φ, 0), (−1/φ, φ, 0), (−1,1,1), (0, 1/φ, φ)` -/

noncomputable def dP : V3 := ![2, 2, 2]
noncomputable def dQ : V3 := ![√5 - 1, √5 + 1, 0]
noncomputable def dQ' : V3 := ![0, √5 - 1, √5 + 1]
noncomputable def dR : V3 := ![1 - √5, √5 + 1, 0]

/-- the five corners of the pentagon are corners of the dodecahedron's face: all at the same distance from the centre,
and the four consecutive sides used here are equal (edge `2/φ`, doubled: squared `24 − 8√5`) -/
theorem D_face : dot dP dP = 12 ∧ dot dQ dQ = 12 ∧ dot dQ' dQ' = 12 ∧ dot dR dR = 12 ∧
    d2 dP dQ = 24 - 8 * √5 ∧ d2 dP dQ' = 24 - 8 * √5 ∧ d2 dQ dR = 24 - 8 * √5 := by
  have h := s5_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [d2, dot, dP, dQ, dQ', dR] <;> grind

theorem D_apexCos : apexCos dP dQ = √5 / 3 := by
  have h := s5_sq
  have h12 : dot dP dP = 12 := D_face.1
  have h12' : dot dQ dQ = 12 := D_face.2.1
  have hd : dot dP dQ = 4 * √5 := by simp [dot, dP, dQ]; ring
  rw [apexCos, h12, h12', hd, ← Real.sqrt_mul (by norm_num)]
  rw [show (12 : ℝ) * 12 = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring

theorem D_baseDihedral : dihedral dP dQ dR 0 = arccos (-1 / √5) / 2 := by
  have h := s5_sq
  have hp := s5_pos
  unfold dihedral ang
  have hx : dot (perp dP dQ dR) (perp dP dQ 0) = 56 * 64 - 24 * 64 * √5 := by
    simp [dot, perp, dP, dQ, dR]; grind
  have hy : dot (perp dP dQ dR) (perp dP dQ dR) = 200 * 64 - 88 * 64 * √5 := by
    simp [dot, perp, dP, dQ, dR]; grind
  have hz : dot (perp dP dQ 0) (perp dP dQ 0) = 24 * 64 - 8 * 64 * √5 := by
    simp [dot, perp, dP, dQ]; grind
  rw [hx, hy, hz]
  have h1 : (-1 : ℝ) ≤ -1 / √5 := by
    rw [le_div_iff₀ hp]; nlinarith
  have h2 : -1 / √5 ≤ (1 : ℝ) := by
    rw [div_le_iff₀ hp]; linarith
  refine arccos_of (c := √((1 + -1 / √5) / 2)) (by nlinarith) (by nlinarith) ?_ ?_
    (cos_half_arccos _ h1 h2) (by linarith [arccos_nonneg (-1 / √5)])
    (by linarith [arccos_le_pi (-1 / √5), pi_pos])
  · refine mul_nonneg (Real.sqrt_nonneg _) (by nlinarith)
  · have hq : 0 ≤ (1 + -1 / √5) / 2 := by linarith
    rw [sq_sqrt' hq]; field_simp; grind

theorem D_sideDihedral : dihedral 0 dP dQ dQ' = 2 * π / 3 := by
  have h := s5_sq
  unfold dihedral ang
  have hx : dot (perp 0 dP dQ) (perp 0 dP dQ') = -6 * 64 := by simp [dot, perp, dP, dQ, dQ']; grind
  have hy : dot (perp 0 dP dQ) (perp 0 dP dQ) = 12 * 64 := by simp [dot, perp, dP, dQ]; grind
  have hz : dot (perp 0 dP dQ') (perp 0 dP dQ') = 12 * 64 := by simp [dot, perp, dP, dQ']; grind
  rw [hx, hy, hz]
  exact arccos_of (c := -1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cos_two_pi_div_three
    (by positivity) (by linarith [pi_pos])

/-! ### Icosahedron pyramid I (Cleo-Icos): corners `(0, ±1, ±φ)` and cyclic, doubled; base `(0,1,φ), (0,−1,φ), (φ,0,1)` -/

noncomputable def iP : V3 := ![0, 2, 1 + √5]
noncomputable def iQ : V3 := ![0, -2, 1 + √5]
noncomputable def iQ' : V3 := ![1 + √5, 0, 2]

theorem I_face : d2 iP iQ = 16 ∧ d2 iP iQ' = 16 ∧ d2 iQ iQ' = 16 ∧
    dot iP iP = 10 + 2 * √5 ∧ dot iQ iQ = 10 + 2 * √5 ∧ dot iQ' iQ' = 10 + 2 * √5 := by
  have h := s5_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [d2, dot, iP, iQ, iQ'] <;> grind

theorem I_apexCos : apexCos iP iQ = 1 / √5 := by
  have h := s5_sq
  have hp := s5_pos
  have hd : dot iP iQ = 2 + 2 * √5 := by simp [dot, iP, iQ]; grind
  rw [apexCos, hd, I_face.2.2.2.1, I_face.2.2.2.2.1, ← Real.sqrt_mul (by positivity),
    show (10 + 2 * √5) * (10 + 2 * √5) = (10 + 2 * √5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  field_simp; grind

theorem I_side_over_base : d2 iP 0 / d2 iP iQ = (5 + √5) / 8 := by
  have h := s5_sq
  rw [I_face.1]; simp [d2, dot, iP]; grind

theorem I_baseDihedral : dihedral iP iQ iQ' 0 = arccos (-√5 / 3) / 2 := by
  have h := s5_sq
  have hp := s5_pos
  unfold dihedral ang
  have hx : dot (perp iP iQ iQ') (perp iP iQ 0) = 16 * 64 := by simp [dot, perp, iP, iQ, iQ']; grind
  have hy : dot (perp iP iQ iQ') (perp iP iQ iQ') = 48 * 64 := by simp [dot, perp, iP, iQ, iQ']; grind
  have hz : dot (perp iP iQ 0) (perp iP iQ 0) = (24 + 8 * √5) * 64 := by simp [dot, perp, iP, iQ]; grind
  rw [hx, hy, hz]
  have h1 : (-1 : ℝ) ≤ -√5 / 3 := by nlinarith
  have h2 : -√5 / 3 ≤ (1 : ℝ) := by nlinarith
  refine arccos_of (c := √((1 + -√5 / 3) / 2)) (by norm_num) (by positivity) ?_ ?_
    (cos_half_arccos _ h1 h2) (by linarith [arccos_nonneg (-√5 / 3)])
    (by linarith [arccos_le_pi (-√5 / 3), pi_pos])
  · exact mul_nonneg (Real.sqrt_nonneg _) (by norm_num)
  · have hq : 0 ≤ (1 + -√5 / 3) / 2 := by nlinarith
    rw [sq_sqrt' hq]; grind

theorem I_sideDihedral : dihedral 0 iP iQ iQ' = 2 * π / 5 := by
  have h := s5_sq
  have hp := s5_pos
  unfold dihedral ang
  have hx : dot (perp 0 iP iQ) (perp 0 iP iQ') = (5 + 3 * √5) * 64 := by simp [dot, perp, iP, iQ, iQ']; grind
  have hy : dot (perp 0 iP iQ) (perp 0 iP iQ) = (20 + 8 * √5) * 64 := by simp [dot, perp, iP, iQ]; grind
  have hz : dot (perp 0 iP iQ') (perp 0 iP iQ') = (20 + 8 * √5) * 64 := by simp [dot, perp, iP, iQ']; grind
  rw [hx, hy, hz]
  exact arccos_of (c := (√5 - 1) / 4) (by positivity) (by positivity) (by nlinarith) (by grind)
    cos_two_pi_div_five (by positivity) (by linarith [pi_pos])

/-! ### Controls: perturbed values fail -/

theorem C_apexCos_control : apexCos cP cQ ≠ 1 / 2 := by rw [C_apexCos]; norm_num
theorem T_apexCos_control : apexCos tP tQ ≠ 1 / 3 := by rw [T_apexCos]; norm_num
theorem O_apexCos_control : apexCos oP oQ ≠ 1 / 3 := by rw [O_apexCos]; norm_num
theorem D_apexCos_control : apexCos dP dQ ≠ 1 / √5 := by
  rw [D_apexCos]; intro h; have := s5_sq; have := s5_pos; field_simp at h; nlinarith
theorem I_apexCos_control : apexCos iP iQ ≠ √5 / 3 := by
  rw [I_apexCos]; intro h; have := s5_sq; have := s5_pos; field_simp at h; nlinarith
theorem C_baseDihedral_control : dihedral cP cQ cQ' 0 ≠ π / 3 := by
  rw [C_baseDihedral]; intro h; linarith [pi_pos]
theorem I_sideDihedral_control : dihedral 0 iP iQ iQ' ≠ π / 3 := by
  rw [I_sideDihedral]; intro h; linarith [pi_pos]
theorem D_sideDihedral_control : dihedral 0 dP dQ dQ' ≠ 2 * π / 5 := by
  rw [D_sideDihedral]; intro h; linarith [pi_pos]
theorem O_sideDihedral_control : dihedral 0 oP oQ oQ' ≠ 2 * π / 3 := by
  rw [O_sideDihedral]; intro h; linarith [pi_pos]
theorem I_side_over_base_control : d2 iP 0 / d2 iP iQ ≠ 5 / 8 := by
  rw [I_side_over_base]; intro h; linarith [s5_pos]

end Rec078
