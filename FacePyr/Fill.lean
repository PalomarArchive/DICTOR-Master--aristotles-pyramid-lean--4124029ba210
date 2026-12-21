/-
Aristotle's Pyramid (DICTO, paper #44), part 4: the three sets `{C}`, `{T, O}`, `{C, T, O}` fill space (the "if" half
of the main theorem), the main theorem as an equivalence, and Corollary 1 as equivalences.

The paper's constructions: "{C}: six cube pyramids make a cube. {T, O}: Maurolico's octet [1] of regular tetrahedra and
octahedra, each cut from its centre into its face pyramids. ... {C, T, O}: place the octet with its octahedra centred at
the integer points of odd coordinate sum (corners at distance 1 along the axes) and its tetrahedra in the unit cubes;
then every face pyramid lies in a slab k ≤ z ≤ k + 1, so the plane z = 0 is made of pyramid faces. Keep the octet's
pyramids below it and fill the half-space above it with unit cubes cut into cube pyramids."

In Lean all three come from the tiling of space by unit cubes (`cubeTiling`, as in DICTO's entry
PALOMAR-2026-11-26-000029) and the general splitting lemma `splitTiling` (`FacePyr/Split.lean`). In the cube
`[−1, 1]³` (`cube2`):
* `refC j`: the six cube pyramids `cIso j '' pyrCSet` (apex at the centre, one face as base) fill the cube with
  disjoint interiors;
* `refT s`, `refO s`: the regular tetrahedron of the four corners with an even number of minus signs, cut from its
  centre into its four face pyramids `tIso s '' pyrTSet`, and at each of the other four corners the octahedron
  pyramid `tIso s '' ((−1, −1, −1) + 2 • pyrOSet)` (a face pyramid of the octahedron centred at that corner, of
  corners at distance 2 along the axes) fill the cube with disjoint interiors.
The unit cube `n` is the image of `cube2` under `x ↦ cubeT n ± x/2` (`cubeG n`: the point reflection when
`n₁ + n₂ + n₃` is even), so that the octahedron pyramids sit at the integer corners of odd coordinate sum: this is the
octet (octahedra centred at the points of odd coordinate sum, one tetrahedron in each unit cube) cut from its centres.
`pyrTiling kind` splits the cube `n` into cube pyramids when `kind n` and into tetrahedron and octahedron pyramids
otherwise: all cubes give `{C}`, none gives `{T, O}`, the cubes with `n₃ ≥ 0` (above the plane `z = 0`) give
`{C, T, O}`. The tiles are congruent copies of `(1/2) • pyrCSet` (cube of edge 1), `(1/2) • pyrTSet` and `pyrOSet`
(tetrahedron and octahedron of edge √2): one size for each kind (`FillsSpaceAt`).

* `fills_C`, `fills_TO`, `fills_CTO`: the three tilings.
* `main_theorem`: a non-empty set of face pyramids fills space if and only if it is `{C}`, `{T, O}` or `{C, T, O}`.
* `corollary1_alone_iff`, `corollary1_pairs_iff`: Corollary 1 (alone exactly the cube pyramid; in pairs exactly the
  tetrahedron and octahedron pyramids).
With Claude (Anthropic). No `sorry`.
-/
module

public import FacePyr.Main
public import FacePyr.Split

@[expose] public section

open Set Module
open scoped RealInnerProductSpace Pointwise

namespace FacePyr

open Packets PacketsGen
open DehnCanon.Library (R3 sol IsPoly)

/-! ### Coordinates and isometries -/

lemma inner_vec (a b c : ℝ) (x : R3) : ⟪!₂[a, b, c], x⟫ = a * x 0 + b * x 1 + c * x 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma mem_sol' {m : Type} {N : m → R3} {B : m → ℝ} {x : R3} : x ∈ sol N B ↔ ∀ j, ⟪N j, x⟫ ≤ B j := Iff.rfl

/-- Sign changes of coordinates. -/
noncomputable def flipL (s : Fin 3 → Bool) : R3 ≃ₗᵢ[ℝ] R3 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if s i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

lemma flipL_apply (s : Fin 3 → Bool) (x : R3) (i : Fin 3) : flipL s x i = if s i then -x i else x i := by
  by_cases h : s i <;> simp [flipL, h]

/-- A permutation of coordinates. -/
noncomputable def permL (e : Equiv.Perm (Fin 3)) : R3 ≃ₗᵢ[ℝ] R3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

lemma permL_apply (e : Equiv.Perm (Fin 3)) (x : R3) (i : Fin 3) : permL e x i = x (e.symm i) := by
  simp [permL]

/-! ### The cube `[−1, 1]³` cut into six cube pyramids -/

/-- Normals of the cube faces: `±e₁, ±e₂, ±e₃`. -/
noncomputable def kN : Fin 6 → R3 :=
  ![!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0], !₂[0, 0, 1], !₂[0, 0, -1]]

/-- The cube `[−1, 1]³`. -/
def cube2 : Set R3 := sol kN ![1, 1, 1, 1, 1, 1]

/-- Normals of the six cube pyramids (towards `+x`, `−x`, `+y`, `−y`, `+z`, `−z`). -/
noncomputable def cN : Fin 6 → Fin 5 → R3 :=
  ![![!₂[1, 0, 0], !₂[-2, 2, 0], !₂[-2, 0, 2], !₂[-2, 0, -2], !₂[-2, -2, 0]],
    ![!₂[-1, 0, 0], !₂[2, -2, 0], !₂[2, 0, -2], !₂[2, 0, 2], !₂[2, 2, 0]],
    ![!₂[0, 1, 0], !₂[2, -2, 0], !₂[0, -2, 2], !₂[0, -2, -2], !₂[-2, -2, 0]],
    ![!₂[0, -1, 0], !₂[-2, 2, 0], !₂[0, 2, -2], !₂[0, 2, 2], !₂[2, 2, 0]],
    ![!₂[0, 0, 1], !₂[0, 2, -2], !₂[2, 0, -2], !₂[-2, 0, -2], !₂[0, -2, -2]],
    ![!₂[0, 0, -1], !₂[0, -2, 2], !₂[-2, 0, 2], !₂[2, 0, 2], !₂[0, 2, 2]]]

/-- Offsets of the cube pyramids. -/
noncomputable def cB : Fin 5 → ℝ := ![1, 0, 0, 0, 0]

/-- The cube pyramid on the face `j` of `[−1, 1]³`. -/
def refC (j : Fin 6) : Set R3 := sol (cN j) cB

/-- The isometries carrying `pyrCSet` (towards `+x`) to the six cube pyramids. -/
noncomputable def cIso : Fin 6 → R3 ≃ₗᵢ[ℝ] R3 :=
  ![LinearIsometryEquiv.refl ℝ R3, LinearIsometryEquiv.neg ℝ, permL (Equiv.swap 0 1),
    (permL (Equiv.swap 0 1)).trans (LinearIsometryEquiv.neg ℝ), permL (Equiv.swap 0 2),
    (permL (Equiv.swap 0 2)).trans (LinearIsometryEquiv.neg ℝ)]

lemma cIso_invol (j : Fin 6) (x : R3) : cIso j (cIso j x) = x := by
  fin_cases j <;> ext i <;> fin_cases i <;> simp [cIso, permL_apply, Equiv.swap_apply_def]

lemma refC_eq (j : Fin 6) : refC j = cIso j '' pyrCSet := by
  ext x
  rw [mem_image_invol _ (cIso_invol j)]
  simp only [refC, pyrCSet, mem_sol']
  constructor
  · intro h i
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    fin_cases j <;> fin_cases i <;>
      simp [cN, cB, pyrCN, pyrCB, cIso, inner_vec, permL_apply, Equiv.swap_apply_def] at h0 h1 h2 h3 h4 ⊢ <;>
      linarith
  · intro h i
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    fin_cases j <;> fin_cases i <;>
      simp [cN, cB, pyrCN, pyrCB, cIso, inner_vec, permL_apply, Equiv.swap_apply_def] at h0 h1 h2 h3 h4 ⊢ <;>
      linarith

/-- Of three numbers, one has the largest absolute value. -/
lemma pick3 (a b c : ℝ) : (|b| ≤ a ∧ |c| ≤ a) ∨ (|b| ≤ -a ∧ |c| ≤ -a) ∨ (|a| ≤ b ∧ |c| ≤ b) ∨
    (|a| ≤ -b ∧ |c| ≤ -b) ∨ (|a| ≤ c ∧ |b| ≤ c) ∨ (|a| ≤ -c ∧ |b| ≤ -c) := by
  have key : (|b| ≤ |a| ∧ |c| ≤ |a|) ∨ (|a| ≤ |b| ∧ |c| ≤ |b|) ∨ (|a| ≤ |c| ∧ |b| ≤ |c|) := by
    rcases le_total |b| |a| with h1 | h1 <;> rcases le_total |c| |a| with h2 | h2 <;>
      rcases le_total |c| |b| with h3 | h3
    all_goals first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha] at h1 h2; exact Or.inl ⟨h1, h2⟩
    · rw [abs_of_nonpos ha] at h1 h2; exact Or.inr (Or.inl ⟨h1, h2⟩)
  · rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb] at h1 h2; exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · rw [abs_of_nonpos hb] at h1 h2; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  · rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc] at h1 h2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
    · rw [abs_of_nonpos hc] at h1 h2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))

/-- **Six cube pyramids make a cube.** -/
lemma refC_union : cube2 = ⋃ j, refC j := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
    simp [kN, inner_vec] at h0 h1 h2 h3 h4 h5
    rcases pick3 (x 0) (x 1) (x 2) with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rw [abs_le] at ha hb
    · exact ⟨0, fun i => by fin_cases i <;> simp [cN, cB, inner_vec] <;> linarith⟩
    · exact ⟨1, fun i => by fin_cases i <;> simp [cN, cB, inner_vec] <;> linarith⟩
    · exact ⟨2, fun i => by fin_cases i <;> simp [cN, cB, inner_vec] <;> linarith⟩
    · exact ⟨3, fun i => by fin_cases i <;> simp [cN, cB, inner_vec] <;> linarith⟩
    · exact ⟨4, fun i => by fin_cases i <;> simp [cN, cB, inner_vec] <;> linarith⟩
    · exact ⟨5, fun i => by fin_cases i <;> simp [cN, cB, inner_vec] <;> linarith⟩
  · rintro ⟨j, h⟩ i
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    fin_cases j <;> fin_cases i <;> simp [cN, cB, kN, inner_vec] at h0 h1 h2 h3 h4 ⊢ <;> linarith

lemma cN_ne (j : Fin 6) (k : Fin 5) : cN j k ≠ 0 := by
  intro h
  have := congrArg (fun v : R3 => ⟪v, v⟫) h
  fin_cases j <;> fin_cases k <;> simp [cN] at this

lemma refC_disj : Pairwise fun j j' : Fin 6 => Disjoint (interior (refC j)) (interior (refC j')) := by
  intro j j' hne
  rw [Set.disjoint_left]
  intro x hx hx'
  have a0 := lt_of_mem_interior_sol hx 1 (cN_ne j 1); have a1 := lt_of_mem_interior_sol hx 2 (cN_ne j 2)
  have a2 := lt_of_mem_interior_sol hx 3 (cN_ne j 3); have a3 := lt_of_mem_interior_sol hx 4 (cN_ne j 4)
  have b0 := lt_of_mem_interior_sol hx' 1 (cN_ne j' 1); have b1 := lt_of_mem_interior_sol hx' 2 (cN_ne j' 2)
  have b2 := lt_of_mem_interior_sol hx' 3 (cN_ne j' 3); have b3 := lt_of_mem_interior_sol hx' 4 (cN_ne j' 4)
  fin_cases j <;> fin_cases j' <;> simp [cN, cB, inner_vec] at hne a0 a1 a2 a3 b0 b1 b2 b3 <;> linarith

/-! ### The cube `[−1, 1]³` cut into four tetrahedron and four octahedron pyramids -/

/-- Normals of the four tetrahedron pyramids (the tetrahedron of the corners with an even number of minus signs,
cut from its centre). -/
noncomputable def tN : Fin 4 → Fin 4 → R3 :=
  ![![!₂[-1, -1, -1], !₂[2, 2, 0], !₂[2, 0, 2], !₂[0, 2, 2]],
    ![!₂[-1, 1, 1], !₂[2, -2, 0], !₂[2, 0, -2], !₂[0, -2, -2]],
    ![!₂[1, -1, 1], !₂[-2, 2, 0], !₂[-2, 0, -2], !₂[0, 2, -2]],
    ![!₂[1, 1, -1], !₂[-2, -2, 0], !₂[-2, 0, 2], !₂[0, -2, 2]]]

/-- Offsets of the tetrahedron pyramids. -/
noncomputable def tB : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- Normals of the four octahedron pyramids at the corners `(−1, −1, −1)`, `(−1, 1, 1)`, `(1, −1, 1)`, `(1, 1, −1)`. -/
noncomputable def oN : Fin 4 → Fin 4 → R3 :=
  ![![!₂[1, 1, 1], !₂[0, 0, -1], !₂[0, -1, 0], !₂[-1, 0, 0]],
    ![!₂[1, -1, -1], !₂[0, 0, 1], !₂[0, 1, 0], !₂[-1, 0, 0]],
    ![!₂[-1, 1, -1], !₂[0, 0, 1], !₂[0, -1, 0], !₂[1, 0, 0]],
    ![!₂[-1, -1, 1], !₂[0, 0, -1], !₂[0, 1, 0], !₂[1, 0, 0]]]

/-- Offsets of the octahedron pyramids. -/
noncomputable def oB : Fin 4 → ℝ := ![-1, 1, 1, 1]

/-- The tetrahedron pyramid `s` in `[−1, 1]³`. -/
def refT (s : Fin 4) : Set R3 := sol (tN s) tB

/-- The octahedron pyramid `s` in `[−1, 1]³`. -/
def refO (s : Fin 4) : Set R3 := sol (oN s) oB

/-- The rotations by `π` about the axes (and the identity): they keep the tetrahedron and permute its faces. -/
noncomputable def tIso : Fin 4 → R3 ≃ₗᵢ[ℝ] R3 :=
  ![LinearIsometryEquiv.refl ℝ R3, flipL ![false, true, true], flipL ![true, false, true],
    flipL ![true, true, false]]

/-- The corner `(−1, −1, −1)`. -/
noncomputable def oT : R3 := !₂[-1, -1, -1]

lemma tIso_invol (s : Fin 4) (x : R3) : tIso s (tIso s x) = x := by
  fin_cases s <;> ext i <;> fin_cases i <;> simp [tIso, flipL_apply]

lemma refT_eq (s : Fin 4) : refT s = tIso s '' pyrTSet := by
  ext x
  rw [mem_image_invol _ (tIso_invol s)]
  simp only [refT, pyrTSet, mem_sol']
  constructor
  · intro h i
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    fin_cases s <;> fin_cases i <;>
      simp [tN, tB, pyrTN, pyrTB, tIso, inner_vec, flipL_apply] at h0 h1 h2 h3 ⊢ <;> linarith
  · intro h i
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    fin_cases s <;> fin_cases i <;>
      simp [tN, tB, pyrTN, pyrTB, tIso, inner_vec, flipL_apply] at h0 h1 h2 h3 ⊢ <;> linarith

lemma refO_eq (s : Fin 4) : refO s =
    ((AffineIsometryEquiv.constVAdd ℝ R3 oT).trans (tIso s).toAffineIsometryEquiv) '' ((2 : ℝ) • pyrOSet) := by
  ext x
  rw [AffineIsometryEquiv.coe_trans, Set.image_comp, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    mem_image_invol _ (tIso_invol s), image_constVAdd _ (by norm_num)]
  simp only [Set.mem_ofPred_eq, refO, pyrOSet, mem_sol']
  constructor
  · intro h i
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    fin_cases s <;> fin_cases i <;>
      simp [oN, oB, pyrON, pyrOB, tIso, oT, inner_vec, flipL_apply] at h0 h1 h2 h3 ⊢ <;> linarith
  · intro h i
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    fin_cases s <;> fin_cases i <;>
      simp [oN, oB, pyrON, pyrOB, tIso, oT, inner_vec, flipL_apply] at h0 h1 h2 h3 ⊢ <;> linarith

/-- Of four numbers, one is the least. -/
lemma pick4 (a b c d : ℝ) : (a ≤ b ∧ a ≤ c ∧ a ≤ d) ∨ (b ≤ a ∧ b ≤ c ∧ b ≤ d) ∨ (c ≤ a ∧ c ≤ b ∧ c ≤ d) ∨
    (d ≤ a ∧ d ≤ b ∧ d ≤ c) := by
  rcases le_total a b with h1 | h1 <;> rcases le_total a c with h2 | h2 <;> rcases le_total a d with h3 | h3 <;>
    rcases le_total b c with h4 | h4 <;> rcases le_total b d with h5 | h5 <;> rcases le_total c d with h6 | h6
  all_goals first
    | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))

/-- **The tetrahedron cut from its centre and the four octahedron pyramids at the other corners make the cube.** -/
lemma refTO_union : cube2 = (⋃ s, refT s) ∪ ⋃ s, refO s := by
  ext x
  rw [mem_union, mem_iUnion, mem_iUnion]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
    simp [kN, inner_vec] at h0 h1 h2 h3 h4 h5
    rcases pick4 (x 0 + x 1 + x 2) (x 0 - x 1 - x 2) (-x 0 + x 1 - x 2) (-x 0 - x 1 + x 2) with
      ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩
    · rcases le_total (x 0 + x 1 + x 2) (-1) with hl | hl
      · exact Or.inr ⟨0, fun i => by fin_cases i <;> simp [oN, oB, inner_vec] <;> linarith⟩
      · exact Or.inl ⟨0, fun i => by fin_cases i <;> simp [tN, tB, inner_vec] <;> linarith⟩
    · rcases le_total (x 0 - x 1 - x 2) (-1) with hl | hl
      · exact Or.inr ⟨1, fun i => by fin_cases i <;> simp [oN, oB, inner_vec] <;> linarith⟩
      · exact Or.inl ⟨1, fun i => by fin_cases i <;> simp [tN, tB, inner_vec] <;> linarith⟩
    · rcases le_total (-x 0 + x 1 - x 2) (-1) with hl | hl
      · exact Or.inr ⟨2, fun i => by fin_cases i <;> simp [oN, oB, inner_vec] <;> linarith⟩
      · exact Or.inl ⟨2, fun i => by fin_cases i <;> simp [tN, tB, inner_vec] <;> linarith⟩
    · rcases le_total (-x 0 - x 1 + x 2) (-1) with hl | hl
      · exact Or.inr ⟨3, fun i => by fin_cases i <;> simp [oN, oB, inner_vec] <;> linarith⟩
      · exact Or.inl ⟨3, fun i => by fin_cases i <;> simp [tN, tB, inner_vec] <;> linarith⟩
  · rintro (⟨s, h⟩ | ⟨s, h⟩) i
    · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      fin_cases s <;> fin_cases i <;> simp [tN, tB, kN, inner_vec] at h0 h1 h2 h3 ⊢ <;> linarith
    · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      fin_cases s <;> fin_cases i <;> simp [oN, oB, kN, inner_vec] at h0 h1 h2 h3 ⊢ <;> linarith

lemma tN_ne (s k : Fin 4) : tN s k ≠ 0 := by
  intro h
  have := congrArg (fun v : R3 => ⟪v, v⟫) h
  fin_cases s <;> fin_cases k <;> simp [tN] at this

lemma oN_ne (s k : Fin 4) : oN s k ≠ 0 := by
  intro h
  have := congrArg (fun v : R3 => ⟪v, v⟫) h
  fin_cases s <;> fin_cases k <;> simp [oN] at this

/-! ### One cube, either split -/

/-- The pieces of one cube: six cube pyramids (`true`), or four tetrahedron and four octahedron pyramids
(`false`). -/
def PieceIdx : Bool → Type
  | true => Fin 6
  | false => Fin 4 ⊕ Fin 4

instance PieceIdx.finite : ∀ b, Finite (PieceIdx b)
  | true => (inferInstance : Finite (Fin 6))
  | false => (inferInstance : Finite (Fin 4 ⊕ Fin 4))

/-- The split of `[−1, 1]³`. -/
def refSplit : (b : Bool) → PieceIdx b → Set R3
  | true => refC
  | false => Sum.elim refT refO

/-- The kind of each piece: 0 cube, 1 tetrahedron, 2 octahedron pyramid. -/
def pieceKind : (b : Bool) → PieceIdx b → Fin 5
  | true => fun _ => 0
  | false => Sum.elim (fun _ => 1) (fun _ => 2)

/-- The sizes: cube pyramids of a cube of edge 1, tetrahedron and octahedron pyramids of edge √2. -/
noncomputable def pyrSize : Fin 5 → ℝ := ![1 / 2, 1 / 2, 1, 1, 1]

lemma ref_union (b : Bool) : cube2 = ⋃ j, refSplit b j := by
  cases b
  · rw [refTO_union]
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨s, h⟩ | ⟨s, h⟩)
      · exact ⟨Sum.inl s, h⟩
      · exact ⟨Sum.inr s, h⟩
    · rintro ⟨s | s, h⟩
      · exact Or.inl ⟨s, h⟩
      · exact Or.inr ⟨s, h⟩
  · exact refC_union

lemma ref_disj (b : Bool) :
    Pairwise fun j j' : PieceIdx b => Disjoint (interior (refSplit b j)) (interior (refSplit b j')) := by
  cases b
  · rintro (s | s) (s' | s') hne <;> rw [Set.disjoint_left] <;> intro x hx hx'
    · have hss : s ≠ s' := fun h => hne (by rw [h])
      have a0 := lt_of_mem_interior_sol hx 0 (tN_ne s 0); have a1 := lt_of_mem_interior_sol hx 1 (tN_ne s 1)
      have a2 := lt_of_mem_interior_sol hx 2 (tN_ne s 2); have a3 := lt_of_mem_interior_sol hx 3 (tN_ne s 3)
      have b0 := lt_of_mem_interior_sol hx' 0 (tN_ne s' 0); have b1 := lt_of_mem_interior_sol hx' 1 (tN_ne s' 1)
      have b2 := lt_of_mem_interior_sol hx' 2 (tN_ne s' 2); have b3 := lt_of_mem_interior_sol hx' 3 (tN_ne s' 3)
      fin_cases s <;> fin_cases s' <;> simp [tN, tB, inner_vec] at hss a0 a1 a2 a3 b0 b1 b2 b3 <;> linarith
    · have a0 := lt_of_mem_interior_sol hx 0 (tN_ne s 0); have a1 := lt_of_mem_interior_sol hx 1 (tN_ne s 1)
      have a2 := lt_of_mem_interior_sol hx 2 (tN_ne s 2); have a3 := lt_of_mem_interior_sol hx 3 (tN_ne s 3)
      have b0 := lt_of_mem_interior_sol hx' 0 (oN_ne s' 0); have b1 := lt_of_mem_interior_sol hx' 1 (oN_ne s' 1)
      have b2 := lt_of_mem_interior_sol hx' 2 (oN_ne s' 2); have b3 := lt_of_mem_interior_sol hx' 3 (oN_ne s' 3)
      fin_cases s <;> fin_cases s' <;> simp [tN, tB, oN, oB, inner_vec] at a0 a1 a2 a3 b0 b1 b2 b3 <;> linarith
    · have a0 := lt_of_mem_interior_sol hx 0 (oN_ne s 0); have a1 := lt_of_mem_interior_sol hx 1 (oN_ne s 1)
      have a2 := lt_of_mem_interior_sol hx 2 (oN_ne s 2); have a3 := lt_of_mem_interior_sol hx 3 (oN_ne s 3)
      have b0 := lt_of_mem_interior_sol hx' 0 (tN_ne s' 0); have b1 := lt_of_mem_interior_sol hx' 1 (tN_ne s' 1)
      have b2 := lt_of_mem_interior_sol hx' 2 (tN_ne s' 2); have b3 := lt_of_mem_interior_sol hx' 3 (tN_ne s' 3)
      fin_cases s <;> fin_cases s' <;> simp [tN, tB, oN, oB, inner_vec] at a0 a1 a2 a3 b0 b1 b2 b3 <;> linarith
    · have hss : s ≠ s' := fun h => hne (by rw [h])
      have a0 := lt_of_mem_interior_sol hx 0 (oN_ne s 0); have a1 := lt_of_mem_interior_sol hx 1 (oN_ne s 1)
      have a2 := lt_of_mem_interior_sol hx 2 (oN_ne s 2); have a3 := lt_of_mem_interior_sol hx 3 (oN_ne s 3)
      have b0 := lt_of_mem_interior_sol hx' 0 (oN_ne s' 0); have b1 := lt_of_mem_interior_sol hx' 1 (oN_ne s' 1)
      have b2 := lt_of_mem_interior_sol hx' 2 (oN_ne s' 2); have b3 := lt_of_mem_interior_sol hx' 3 (oN_ne s' 3)
      fin_cases s <;> fin_cases s' <;> simp [oN, oB, inner_vec] at hss a0 a1 a2 a3 b0 b1 b2 b3 <;> linarith
  · exact refC_disj

/-- Each piece is a similar copy of its face pyramid, at twice the size `pyrSize`. -/
lemma ref_similar (b : Bool) (j : PieceIdx b) : ∃ g : R3 ≃ᵃⁱ[ℝ] R3,
    refSplit b j = g '' ((2 * pyrSize (pieceKind b j)) • facePyr (pieceKind b j)) := by
  cases b
  · rcases j with s | s
    · refine ⟨(tIso s).toAffineIsometryEquiv, ?_⟩
      have h2 : (2 * pyrSize 1 : ℝ) = 1 := by norm_num [pyrSize]
      show refT s = _ '' ((2 * pyrSize 1) • pyrTSet)
      rw [h2, one_smul, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
      exact refT_eq s
    · refine ⟨(AffineIsometryEquiv.constVAdd ℝ R3 oT).trans (tIso s).toAffineIsometryEquiv, ?_⟩
      have h2 : (2 * pyrSize 2 : ℝ) = 2 := by norm_num [pyrSize]
      show refO s = _ '' ((2 * pyrSize 2) • pyrOSet)
      rw [h2]
      exact refO_eq s
  · refine ⟨(cIso j).toAffineIsometryEquiv, ?_⟩
    have h2 : (2 * pyrSize 0 : ℝ) = 1 := by norm_num [pyrSize]
    show refC j = _ '' ((2 * pyrSize 0) • pyrCSet)
    rw [h2, one_smul, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    exact refC_eq j

lemma facePyr_isPoly (k : Fin 5) (hk : k = 0 ∨ k = 1 ∨ k = 2) : IsPoly (facePyr k) := by
  rcases hk with rfl | rfl | rfl
  · exact isPoly_pyrC
  · exact isPoly_pyrT
  · exact isPoly_pyrO

lemma facePyr_interior (k : Fin 5) (hk : k = 0 ∨ k = 1 ∨ k = 2) : (interior (facePyr k)).Nonempty := by
  rcases hk with rfl | rfl | rfl
  · exact pyrC_interior
  · exact pyrT_interior
  · exact pyrO_interior

lemma pieceKind_cases (b : Bool) (j : PieceIdx b) :
    (b = true ∧ pieceKind b j = 0) ∨ (b = false ∧ (pieceKind b j = 1 ∨ pieceKind b j = 2)) := by
  cases b
  · rcases j with s | s
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · exact Or.inr ⟨rfl, Or.inr rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

lemma pieceKind_012 (b : Bool) (j : PieceIdx b) :
    pieceKind b j = 0 ∨ pieceKind b j = 1 ∨ pieceKind b j = 2 := by
  rcases pieceKind_cases b j with ⟨_, h⟩ | ⟨_, h | h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

lemma ref_similar' (b : Bool) (j : PieceIdx b) :
    SimilarCopy (refSplit b j) (facePyr (pieceKind b j)) := by
  obtain ⟨g, hg⟩ := ref_similar b j
  refine ⟨g, _, ?_, hg⟩
  rcases pieceKind_012 b j with h | h | h <;> rw [h] <;> norm_num [pyrSize]

/-! ### The unit cubes -/

/-- Offsets of the unit cube `[n₁, n₁+1] × [n₂, n₂+1] × [n₃, n₃+1]`, for the normals `kN`. -/
noncomputable def cubeB (n : ℤ × ℤ × ℤ) : Fin 6 → ℝ :=
  ![n.1 + 1, -n.1, n.2.1 + 1, -n.2.1, n.2.2 + 1, -n.2.2]

/-- Centre of the unit cube `n`. -/
noncomputable def cubeT (n : ℤ × ℤ × ℤ) : R3 := !₂[n.1 + 1/2, n.2.1 + 1/2, n.2.2 + 1/2]

/-- The motion placing `(1/2) • [−1, 1]³` as the unit cube `n`: the point reflection in the centre when `n₁ + n₂ + n₃`
is even, the translation otherwise; so the corners `(−1, −1, −1)`, `(−1, 1, 1)`, `(1, −1, 1)`, `(1, 1, −1)` go to the
integer corners of odd coordinate sum. -/
noncomputable def cubeG (n : ℤ × ℤ × ℤ) : R3 ≃ᵃⁱ[ℝ] R3 :=
  if Even (n.1 + n.2.1 + n.2.2) then negT (cubeT n) else AffineIsometryEquiv.constVAdd ℝ R3 (cubeT n)

lemma cube_eq (n : ℤ × ℤ × ℤ) : sol kN (cubeB n) = cubeG n '' ((2⁻¹ : ℝ) • cube2) := by
  unfold cubeG
  split_ifs
  · rw [image_negT _ (by norm_num)]
    ext x
    simp only [Set.mem_ofPred_eq, cube2, mem_sol']
    constructor
    · intro h j
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
      simp [kN, cubeB, inner_vec] at h0 h1 h2 h3 h4 h5
      fin_cases j <;> simp [kN, cubeT, inner_vec] <;> linarith
    · intro h j
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
      simp [kN, cubeT, inner_vec] at h0 h1 h2 h3 h4 h5
      fin_cases j <;> simp [kN, cubeB, inner_vec] <;> linarith
  · rw [image_constVAdd _ (by norm_num)]
    ext x
    simp only [Set.mem_ofPred_eq, cube2, mem_sol']
    constructor
    · intro h j
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
      simp [kN, cubeB, inner_vec] at h0 h1 h2 h3 h4 h5
      fin_cases j <;> simp [kN, cubeT, inner_vec] <;> linarith
    · intro h j
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
      simp [kN, cubeT, inner_vec] at h0 h1 h2 h3 h4 h5
      fin_cases j <;> simp [kN, cubeB, inner_vec] <;> linarith

lemma cube2_bounded : Bornology.IsBounded cube2 := by
  rw [refC_union]
  exact Bornology.isBounded_iUnion.2 fun j =>
    (similar_isPoly (by rw [refC_eq j]; exact ⟨(cIso j).toAffineIsometryEquiv, 1, one_pos, by simp⟩)
      isPoly_pyrC).1

/-- **The tiling of space by unit cubes** (as in DICTO's entry PALOMAR-2026-11-26-000029). -/
noncomputable def cubeTiling : ConvexTiling (ℤ × ℤ × ℤ) R3 :=
  mkTiling kN cubeB
    (fun k => by
      intro h
      have := congrArg (fun v : R3 => ⟪v, v⟫) h
      fin_cases k <;> simp [kN] at this)
    (fun n => by
      rw [cube_eq]
      exact (cubeG n).isometry.lipschitzWith.isBounded_image (cube2_bounded.smul₀ _))
    (fun n => ⟨cubeT n, fun k => by fin_cases k <;> simp [kN, cubeB, cubeT, inner_vec] <;> linarith⟩)
    (fun x => by
      refine ⟨(⌊x 0⌋, ⌊x 1⌋, ⌊x 2⌋), fun j => ?_⟩
      have := Int.floor_le (x 0); have := Int.lt_floor_add_one (x 0)
      have := Int.floor_le (x 1); have := Int.lt_floor_add_one (x 1)
      have := Int.floor_le (x 2); have := Int.lt_floor_add_one (x 2)
      fin_cases j <;> simp [kN, cubeB, inner_vec] <;> linarith)
    (fun ⟨a, b, c⟩ ⟨a', b', c'⟩ x hi hj => by
      have i0 := hi 0; have i1 := hi 1; have i2 := hi 2; have i3 := hi 3; have i4 := hi 4; have i5 := hi 5
      have j0 := hj 0; have j1 := hj 1; have j2 := hj 2; have j3 := hj 3; have j4 := hj 4; have j5 := hj 5
      simp [kN, cubeB, inner_vec] at i0 i1 i2 i3 i4 i5 j0 j1 j2 j3 j4 j5
      rw [int_eq_of (u := x 0) (a := a) (a' := a') (by linarith) (by linarith) (by linarith) (by linarith),
        int_eq_of (u := x 1) (a := b) (a' := b') (by linarith) (by linarith) (by linarith) (by linarith),
        int_eq_of (u := x 2) (a := c) (a' := c') (by linarith) (by linarith) (by linarith) (by linarith)])
    (fun x => by
      refine ((Set.finite_Icc (⌊x 0⌋ - 2) (⌊x 0⌋ + 2)).prod ((Set.finite_Icc (⌊x 1⌋ - 2) (⌊x 1⌋ + 2)).prod
        (Set.finite_Icc (⌊x 2⌋ - 2) (⌊x 2⌋ + 2)))).subset ?_
      rintro ⟨a, b, c⟩ ⟨y, hy, hU⟩
      have i0 := hy 0; have i1 := hy 1; have i2 := hy 2; have i3 := hy 3; have i4 := hy 4; have i5 := hy 5
      obtain ⟨l0, r0⟩ := abs_lt.1 (hU 0)
      obtain ⟨l2, r2⟩ := abs_lt.1 (hU 2)
      obtain ⟨l4, r4⟩ := abs_lt.1 (hU 4)
      simp [kN, cubeB, inner_vec] at i0 i1 i2 i3 i4 i5 l0 r0 l2 r2 l4 r4
      exact ⟨int_near (u := y 0) (by linarith) (by linarith) (by linarith) (by linarith),
        int_near (u := y 1) (by linarith) (by linarith) (by linarith) (by linarith),
        int_near (u := y 2) (by linarith) (by linarith) (by linarith) (by linarith)⟩)

/-! ### The three tilings -/

/-- The unit cube `n`, split as `b` says. -/
lemma cube_split (b : Bool) (n : ℤ × ℤ × ℤ) :
    sol kN (cubeB n) = (⋃ j, cubeG n '' ((2⁻¹ : ℝ) • refSplit b j)) ∧
    Pairwise fun j j' : PieceIdx b => Disjoint (interior (cubeG n '' ((2⁻¹ : ℝ) • refSplit b j)))
      (interior (cubeG n '' ((2⁻¹ : ℝ) • refSplit b j'))) := by
  have hc : (2⁻¹ : ℝ) ≠ 0 := by norm_num
  obtain ⟨h1, h2⟩ := split_image (simHomeo (cubeG n) hc) (ref_union b) (ref_disj b)
  refine ⟨?_, fun j j' hjj => ?_⟩
  · rw [cube_eq, ← simHomeo_image _ hc, h1]
    exact iUnion_congr fun j => simHomeo_image _ hc _
  · have := h2 hjj
    dsimp only at this
    rwa [simHomeo_image, simHomeo_image] at this

/-- **The pyramid tilings.** Each unit cube `n` is split into six cube pyramids when `kind n`, and into four
tetrahedron and four octahedron pyramids (the octet cut from its centres) otherwise. -/
noncomputable def pyrTiling (kind : ℤ × ℤ × ℤ → Bool) : ConvexTiling (Σ n : ℤ × ℤ × ℤ, PieceIdx (kind n)) R3 :=
  splitTiling cubeTiling (fun n j => cubeG n '' ((2⁻¹ : ℝ) • refSplit (kind n) j))
    (fun n j => similar_isPoly (similar_trans ⟨cubeG n, 2⁻¹, by norm_num, rfl⟩ (ref_similar' (kind n) j))
      (facePyr_isPoly _ (pieceKind_012 _ _)))
    (fun n j => similar_interior (similar_trans ⟨cubeG n, 2⁻¹, by norm_num, rfl⟩ (ref_similar' (kind n) j))
      (facePyr_interior _ (pieceKind_012 _ _)))
    (fun n => (cube_split (kind n) n).1)
    (fun n => (cube_split (kind n) n).2)

/-- Every tile of `pyrTiling` is a congruent copy of `pyrSize k • facePyr k`, `k` the kind of the piece. -/
lemma pyrTiling_tile (kind : ℤ × ℤ × ℤ → Bool) (p : Σ n : ℤ × ℤ × ℤ, PieceIdx (kind n)) :
    ∃ g : R3 ≃ᵃⁱ[ℝ] R3, (pyrTiling kind).P p =
      g '' (pyrSize (pieceKind (kind p.1) p.2) • facePyr (pieceKind (kind p.1) p.2)) := by
  obtain ⟨g, hg⟩ := ref_similar (kind p.1) p.2
  obtain ⟨G, hG⟩ := image_image_smul (cubeG p.1) g 2⁻¹ (2 * pyrSize (pieceKind (kind p.1) p.2))
    (facePyr (pieceKind (kind p.1) p.2))
  refine ⟨G, ?_⟩
  show cubeG p.1 '' ((2⁻¹ : ℝ) • refSplit (kind p.1) p.2) = _
  rw [hg, hG, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]

lemma pyrTiling_used (kind : ℤ × ℤ × ℤ → Bool) (n : ℤ × ℤ × ℤ) (j : PieceIdx (kind n)) :
    ∃ i, ∃ g : R3 ≃ᵃⁱ[ℝ] R3,
      (pyrTiling kind).P i = g '' (pyrSize (pieceKind (kind n) j) • facePyr (pieceKind (kind n) j)) :=
  ⟨⟨n, j⟩, pyrTiling_tile kind ⟨n, j⟩⟩

lemma exists_piece (b : Bool) (k : Fin 5) (h : (b = true ∧ k = 0) ∨ (b = false ∧ (k = 1 ∨ k = 2))) :
    ∃ j : PieceIdx b, pieceKind b j = k := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact ⟨(0 : Fin 6), rfl⟩
  · exact ⟨Sum.inl 0, rfl⟩
  · exact ⟨Sum.inr 0, rfl⟩

/-- `U` fills space with congruent copies (mirror images allowed) of the pyramids `c k • facePyr k`, one size for
each kind: some tiling of 3-space by convex polytopes has every tile the image of `c k • facePyr k` under a rigid
motion for some `k ∈ U`, and uses every pyramid of `U`. -/
def FillsSpaceAt (U : Finset (Fin 5)) (c : Fin 5 → ℝ) : Prop :=
  ∃ (ι : Type) (T : ConvexTiling ι R3), (∀ i, ∃ k ∈ U, ∃ g : R3 ≃ᵃⁱ[ℝ] R3, T.P i = g '' (c k • facePyr k)) ∧
    ∀ k ∈ U, ∃ i, ∃ g : R3 ≃ᵃⁱ[ℝ] R3, T.P i = g '' (c k • facePyr k)

lemma fillsSpaceAt_of (kind : ℤ × ℤ × ℤ → Bool) (U : Finset (Fin 5))
    (hU : ∀ n (j : PieceIdx (kind n)), pieceKind (kind n) j ∈ U)
    (hused : ∀ k ∈ U, ∃ n, ∃ j : PieceIdx (kind n), pieceKind (kind n) j = k) : FillsSpaceAt U pyrSize := by
  refine ⟨_, pyrTiling kind, fun p => ?_, fun k hk => ?_⟩
  · obtain ⟨g, hg⟩ := pyrTiling_tile kind p
    exact ⟨_, hU p.1 p.2, g, hg⟩
  · obtain ⟨n, j, rfl⟩ := hused k hk
    exact pyrTiling_used kind n j

/-- **`{C}` fills space**: six cube pyramids make a cube, and cubes fill space. -/
theorem fills_C : FillsSpaceAt {0} ![1 / 2, 1 / 2, 1, 1, 1] := by
  refine fillsSpaceAt_of (fun _ => true) {0} (fun n j => ?_) (fun k hk => ?_)
  · rcases pieceKind_cases _ j with ⟨_, h⟩ | ⟨h, _⟩
    · rw [h]; exact Finset.mem_singleton_self 0
    · exact absurd h (by decide)
  · rw [Finset.mem_singleton] at hk
    exact ⟨(0, 0, 0), exists_piece _ k (Or.inl ⟨rfl, hk⟩)⟩

/-- **`{T, O}` fills space**: the octet of regular tetrahedra and octahedra, each cut from its centre into its face
pyramids. -/
theorem fills_TO : FillsSpaceAt {1, 2} ![1 / 2, 1 / 2, 1, 1, 1] := by
  refine fillsSpaceAt_of (fun _ => false) {1, 2} (fun n j => ?_) (fun k hk => ?_)
  · rcases pieceKind_cases _ j with ⟨h, _⟩ | ⟨_, h | h⟩
    · exact absurd h (by decide)
    · rw [h]; decide
    · rw [h]; decide
  · have hk' : k = 1 ∨ k = 2 := by simpa using hk
    exact ⟨(0, 0, 0), exists_piece _ k (Or.inr ⟨rfl, hk'⟩)⟩

/-- **`{C, T, O}` fills space**: the octet cut from its centres below the plane `z = 0`, unit cubes cut into cube
pyramids above it. -/
theorem fills_CTO : FillsSpaceAt {0, 1, 2} ![1 / 2, 1 / 2, 1, 1, 1] := by
  refine fillsSpaceAt_of (fun n => decide (0 ≤ n.2.2)) {0, 1, 2} (fun n j => ?_) (fun k hk => ?_)
  · rcases pieceKind_012 _ j with h | h | h <;> rw [h] <;> decide
  · have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by simpa using hk
    rcases hk' with rfl | hk'
    · exact ⟨(0, 0, 0), exists_piece _ 0 (Or.inl ⟨by decide, rfl⟩)⟩
    · exact ⟨(0, 0, -1), exists_piece _ k (Or.inr ⟨by decide, hk'⟩)⟩

/-- A set that fills space with one size per kind fills space. -/
lemma fillsSpace_of_at {U : Finset (Fin 5)} {c : Fin 5 → ℝ} (hc : ∀ k ∈ U, 0 < c k) (h : FillsSpaceAt U c) :
    FillsSpace U := by
  obtain ⟨ι, T, h1, h2⟩ := h
  refine ⟨ι, T, fun i => ?_, fun k hk => ?_⟩
  · obtain ⟨k, hk, g, hg⟩ := h1 i
    exact ⟨k, hk, g, c k, hc k hk, hg⟩
  · obtain ⟨i, g, hg⟩ := h2 k hk
    exact ⟨i, g, c k, hc k hk, hg⟩

lemma pyrSize_pos (k : Fin 5) : 0 < (![1 / 2, 1 / 2, 1, 1, 1] : Fin 5 → ℝ) k := by
  fin_cases k <;> norm_num

/-! ### The main theorem and Corollary 1 -/

/-- **Main theorem.** A non-empty set of the five face pyramids fills space if and only if it is `{C}`, `{T, O}`
or `{C, T, O}` (0 cube, 1 tetrahedron, 2 octahedron). -/
theorem main_theorem (U : Finset (Fin 5)) (hU : U.Nonempty) :
    FillsSpace U ↔ U = {0} ∨ U = {1, 2} ∨ U = {0, 1, 2} := by
  refine ⟨main_theorem_only_if U hU, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact fillsSpace_of_at (fun k _ => pyrSize_pos k) fills_C
  · exact fillsSpace_of_at (fun k _ => pyrSize_pos k) fills_TO
  · exact fillsSpace_of_at (fun k _ => pyrSize_pos k) fills_CTO

/-- **Corollary 1, alone.** A single face pyramid fills space alone if and only if it is the cube's. -/
theorem corollary1_alone_iff (k : Fin 5) : FillsSpace {k} ↔ k = 0 := by
  refine ⟨corollary1_alone k, ?_⟩
  rintro rfl
  exact fillsSpace_of_at (fun k _ => pyrSize_pos k) fills_C

/-- **Corollary 1, pairs.** Two different face pyramids fill space together if and only if they are the
tetrahedron's and the octahedron's. -/
theorem corollary1_pairs_iff (k l : Fin 5) (hkl : k ≠ l) :
    FillsSpace {k, l} ↔ ({k, l} : Finset (Fin 5)) = {1, 2} := by
  refine ⟨corollary1_pairs k l hkl, fun h => ?_⟩
  rw [h]
  exact fillsSpace_of_at (fun k _ => pyrSize_pos k) fills_TO

end FacePyr
