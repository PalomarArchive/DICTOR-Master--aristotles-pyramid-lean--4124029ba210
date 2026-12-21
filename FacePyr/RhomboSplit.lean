/-
Aristotle's Pyramid (DICTO, paper #44), Corollary 3 in one frame: the planes `x + y + z = 1, 2` cut the prolate golden
rhombohedron into a Cleo-Icos at each sharp corner and Antonius in the middle; the three lines from the icosahedron's
centre to the corners of a face meet at `arccos (1/√5)`, the angle of the golden rhombus.

The paper: "the three lines from the icosahedron's centre to the corners of a face meet at arccos(1/√5) ≈ 63.43°, the
angle of the golden rhombus, so they span a prolate golden rhombohedron, and the planes x + y + z = 1 and 2 (in
coordinates along those lines) cut it into a Cleo-Icos at each sharp corner and Antonius in the middle".

The solids `Cleo`, `Rhombo` and `Antonius` of `DictoNesting/Aristotle44.lean` are each translated to their centroid.
Here they are placed in the paper's frame, the sharp corner of the rhombohedron at the icosahedron's centre `0`, by
translations along the long diagonal `v₁ + v₂ + v₃` (and, for the far Cleo-Icos, the point reflection):

* `rhombo_coords`: `⟪cutN, a v₁ + b v₂ + c v₃⟫ = a + b + c` (so `⟪cutN, x⟫` is `x + y + z` in coordinates along
  `v₁, v₂, v₃`), and the placed rhombohedron `rhomboAt0` is `{a v₁ + b v₂ + c v₃ | 0 ≤ a, b, c ≤ 1}`;
* `rhombo_split`: the placed Cleo-Icos `cleoAt0`, Antonius `antoniusMid` and the reflected Cleo-Icos `cleoFar` are the
  parts of `rhomboAt0` with `x + y + z ≤ 1`, `1 ≤ x + y + z ≤ 2` and `2 ≤ x + y + z`; their union is the rhombohedron
  and their interiors are pairwise disjoint;
* `Rec078.I_goldenAngle`: the corners `iP, iQ, iQ'` (the face `2v₁, 2v₂, 2v₃` of `Rec078/Pyramids.lean`) meet
  pairwise at `arccos (1/√5)` seen from the centre.

With Claude (Anthropic). No `sorry`.
-/
module

public import DictoNesting.Aristotle44
public import Rec078.Pyramids
public import FacePyr.Split

@[expose] public section

open Set
open scoped RealInnerProductSpace Pointwise

namespace Rec078

open Real

/-- **The golden rhombus angle** (Corollary 3): the lines from the icosahedron's centre to the three corners of a
face meet pairwise at `arccos (1/√5)`. -/
theorem I_goldenAngle : ang iP iQ = arccos (1 / √5) ∧ ang iP iQ' = arccos (1 / √5) ∧
    ang iQ iQ' = arccos (1 / √5) := by
  have h := s5_sq
  have hp := s5_pos
  have key : ∀ u w : V3, dot u w = 2 + 2 * √5 → dot u u = 10 + 2 * √5 → dot w w = 10 + 2 * √5 →
      ang u w = arccos (1 / √5) := by
    intro u w hd hu hw
    rw [ang, hd, hu, hw, ← Real.sqrt_mul (by positivity),
      show (10 + 2 * √5) * (10 + 2 * √5) = (10 + 2 * √5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    congr 1
    field_simp
    grind
  refine ⟨key _ _ ?_ I_face.2.2.2.1 I_face.2.2.2.2.1, key _ _ ?_ I_face.2.2.2.1 I_face.2.2.2.2.2,
    key _ _ ?_ I_face.2.2.2.2.1 I_face.2.2.2.2.2⟩ <;> simp [dot, iP, iQ, iQ'] <;> grind

end Rec078

namespace FacePyr

open DehnCanon.Library (R3 sol inner3)
open DictoHeptahedraProof DictoNesting DictoNesting.Aristotle44

/-- The corner `v₁ = (0, 1, φ)` of a face of the icosahedron of edge 2. -/
noncomputable def icoV1 : R3 := !₂[0, 1, gold]
/-- The corner `v₂ = (0, −1, φ)`. -/
noncomputable def icoV2 : R3 := !₂[0, -1, gold]
/-- The corner `v₃ = (φ, 0, 1)`. -/
noncomputable def icoV3 : R3 := !₂[gold, 0, 1]
/-- The long diagonal `v₁ + v₂ + v₃` of the golden rhombohedron. -/
noncomputable def rhomboDiag : R3 := icoV1 + icoV2 + icoV3
/-- The normal of the cutting planes: `⟪cutN, a v₁ + b v₂ + c v₃⟫ = a + b + c` (`rhombo_coords`). -/
noncomputable def cutN : R3 := !₂[2 * gold - 3, 0, gold - 1]
/-- The golden rhombohedron with its sharp corner at the icosahedron's centre: `Rhombo` translated by `½(v₁ + v₂ + v₃)`. -/
noncomputable def rhomboAt0 : Set R3 := ((1 / 2 : ℝ) • rhomboDiag) +ᵥ Rhombo
/-- The Cleo-Icos at the sharp corner `0`: `Cleo` translated by `¼(v₁ + v₂ + v₃)`. -/
noncomputable def cleoAt0 : Set R3 := ((1 / 4 : ℝ) • rhomboDiag) +ᵥ Cleo
/-- Antonius in the middle: `Antonius` translated by `½(v₁ + v₂ + v₃)`. -/
noncomputable def antoniusMid : Set R3 := ((1 / 2 : ℝ) • rhomboDiag) +ᵥ Antonius
/-- The Cleo-Icos at the far sharp corner `v₁ + v₂ + v₃`: `Cleo` reflected in the centre and translated by
`¾(v₁ + v₂ + v₃)`. -/
noncomputable def cleoFar : Set R3 := ((3 / 4 : ℝ) • rhomboDiag) +ᵥ -Cleo

/-! ### Coordinates along `v₁, v₂, v₃` -/

/-- `a v₁ + b v₂ + c v₃`. -/
noncomputable def bv (a b c : ℝ) : R3 := a • icoV1 + b • icoV2 + c • icoV3

lemma bv_eq (a b c : ℝ) : bv a b c = !₂[gold * c, a - b, gold * a + gold * b + c] := by
  ext i; fin_cases i <;> simp [bv, icoV1, icoV2, icoV3] <;> ring

lemma bv_surj (x : R3) : ∃ a b c : ℝ, x = bv a b c := by
  have g2 := gold_sq
  refine ⟨((gold - 1) * (x 2 - (gold - 1) * x 0) + x 1) / 2, ((gold - 1) * (x 2 - (gold - 1) * x 0) - x 1) / 2,
    (gold - 1) * x 0, ?_⟩
  rw [bv_eq]; ext i; fin_cases i <;> simp
  · linear_combination (-x 0) * g2
  · ring
  · linear_combination (-(x 2 - (gold - 1) * x 0)) * g2

lemma cut_bv (a b c : ℝ) : ⟪cutN, bv a b c⟫ = a + b + c := by
  have g2 := gold_sq
  rw [bv_eq, cutN, inner3]; simp
  linear_combination (a + b + 2 * c) * g2

lemma bv_shift (q k a b c : ℝ) :
    k • (-(q • rhomboDiag) + bv a b c) = bv (k * (a - q)) (k * (b - q)) (k * (c - q)) := by
  simp only [bv, rhomboDiag]; module

lemma bv_shift_neg (q k a b c : ℝ) :
    k • -(-(q • rhomboDiag) + bv a b c) = bv (k * (q - a)) (k * (q - b)) (k * (q - c)) := by
  simp only [bv, rhomboDiag]; module

lemma inner_bv (u : ZV) (a b c : ℝ) :
    ⟪toR3 (evV u), bv a b c⟫ = ev u.1 * (gold * c) + ev u.2.1 * (a - b) + ev u.2.2 * (gold * a + gold * b + c) := by
  rw [real_inner_comm, bv_eq, inner3]; simp [toR3, evV]; ring

lemma mem_sol_bv {m : ℕ} (A : Fin m → ZV) (B : Fin m → ZP) (a b c : ℝ) :
    bv a b c ∈ sol (nR A) (bR B) ↔ ∀ i, ev (A i).1 * (gold * c) + ev (A i).2.1 * (a - b) +
      ev (A i).2.2 * (gold * a + gold * b + c) ≤ ev (B i) := by
  simp only [sol, mem_ofPred_eq, nR, bR, inner_bv]

/-! ### The four placed solids in these coordinates -/

lemma mem_rhomboAt0 (a b c : ℝ) :
    bv a b c ∈ rhomboAt0 ↔ 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 := by
  have g2 := gold_sq
  have g1 := one_lt_gold
  rw [rhomboAt0, Rhombo, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    mem_smul_set_iff_inv_smul_mem₀ (by norm_num), bv_shift, mem_sol_bv]
  have ha : gold * gold * a = (gold + 1) * a := by rw [g2]
  have hb : gold * gold * b = (gold + 1) * b := by rw [g2]
  have hc : gold * gold * c = (gold + 1) * c := by rw [g2]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
    clear h
    simp [VolA44Rhombo.sA, VolA44Rhombo.sB, ev] at h0 h1 h2 h3 h4 h5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ i
    fin_cases i <;> simp [VolA44Rhombo.sA, VolA44Rhombo.sB, ev] <;> nlinarith

lemma mem_antoniusMid (a b c : ℝ) :
    bv a b c ∈ antoniusMid ↔ (0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1) ∧
      (1 ≤ a + b + c ∧ a + b + c ≤ 2) := by
  have g2 := gold_sq
  have g1 := one_lt_gold
  rw [antoniusMid, Antonius, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    mem_smul_set_iff_inv_smul_mem₀ (by norm_num), bv_shift, mem_sol_bv]
  have ha : gold * gold * a = (gold + 1) * a := by rw [g2]
  have hb : gold * gold * b = (gold + 1) * b := by rw [g2]
  have hc : gold * gold * c = (gold + 1) * c := by rw [g2]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
    have h6 := h 6; have h7 := h 7
    clear h
    simp [VolA44Antonius.sA, VolA44Antonius.sB, ev] at h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ i
    fin_cases i <;> simp [VolA44Antonius.sA, VolA44Antonius.sB, ev] <;> nlinarith

lemma mem_cleoAt0 (a b c : ℝ) :
    bv a b c ∈ cleoAt0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c ≤ 1 := by
  have g2 := gold_sq
  have g1 := one_lt_gold
  rw [cleoAt0, Cleo, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    mem_smul_set_iff_inv_smul_mem₀ (by norm_num), bv_shift, mem_sol_bv]
  have ha : gold * gold * a = (gold + 1) * a := by rw [g2]
  have hb : gold * gold * b = (gold + 1) * b := by rw [g2]
  have hc : gold * gold * c = (gold + 1) * c := by rw [g2]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    clear h
    simp [VolA44Cleo.sA, VolA44Cleo.sB, ev] at h0 h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3, h4⟩ i
    fin_cases i <;> simp [VolA44Cleo.sA, VolA44Cleo.sB, ev] <;> nlinarith

lemma mem_cleoFar (a b c : ℝ) :
    bv a b c ∈ cleoFar ↔ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ 2 ≤ a + b + c := by
  have g2 := gold_sq
  have g1 := one_lt_gold
  rw [cleoFar, Cleo, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg,
    mem_smul_set_iff_inv_smul_mem₀ (by norm_num), bv_shift_neg, mem_sol_bv]
  have ha : gold * gold * a = (gold + 1) * a := by rw [g2]
  have hb : gold * gold * b = (gold + 1) * b := by rw [g2]
  have hc : gold * gold * c = (gold + 1) * c := by rw [g2]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    clear h
    simp [VolA44Cleo.sA, VolA44Cleo.sB, ev] at h0 h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3, h4⟩ i
    fin_cases i <;> simp [VolA44Cleo.sA, VolA44Cleo.sB, ev] <;> nlinarith

/-! ### Corollary 3 in one frame -/

/-- **Coordinates along `v₁, v₂, v₃`.** `⟪cutN, x⟫` is `x + y + z` in coordinates along the three lines from the
centre to the corners `v₁, v₂, v₃` of a face, and the placed golden rhombohedron is the set of points with all three
coordinates in `[0, 1]`. -/
theorem rhombo_coords :
    (∀ a b c : ℝ, ⟪cutN, a • icoV1 + b • icoV2 + c • icoV3⟫ = a + b + c) ∧
    rhomboAt0 = {x | ∃ a b c : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
      x = a • icoV1 + b • icoV2 + c • icoV3} := by
  refine ⟨fun a b c => cut_bv a b c, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a, b, c, rfl⟩ := bv_surj x
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (mem_rhomboAt0 a b c).1 hx
    exact ⟨a, b, c, h1, h2, h3, h4, h5, h6, rfl⟩
  · rintro ⟨a, b, c, h1, h2, h3, h4, h5, h6, rfl⟩
    exact (mem_rhomboAt0 a b c).2 ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Corollary 3: the cut of the golden rhombohedron.** The planes `x + y + z = 1` and `x + y + z = 2` (in coordinates
along `v₁, v₂, v₃`, `rhombo_coords`) cut the golden rhombohedron `rhomboAt0` into the Cleo-Icos `cleoAt0` at the sharp
corner `0`, Antonius `antoniusMid` in the middle and the Cleo-Icos `cleoFar` at the far sharp corner (each a translate,
the last of the point reflection, of `Cleo` and `Antonius`); the three pieces make up the rhombohedron, with pairwise
disjoint interiors. -/
theorem rhombo_split :
    cleoAt0 = rhomboAt0 ∩ {x | ⟪cutN, x⟫ ≤ 1} ∧
    antoniusMid = rhomboAt0 ∩ {x | 1 ≤ ⟪cutN, x⟫ ∧ ⟪cutN, x⟫ ≤ 2} ∧
    cleoFar = rhomboAt0 ∩ {x | 2 ≤ ⟪cutN, x⟫} ∧
    rhomboAt0 = cleoAt0 ∪ antoniusMid ∪ cleoFar ∧
    Disjoint (interior cleoAt0) (interior antoniusMid) ∧ Disjoint (interior antoniusMid) (interior cleoFar) ∧
    Disjoint (interior cleoAt0) (interior cleoFar) := by
  have e1 : cleoAt0 = rhomboAt0 ∩ {x | ⟪cutN, x⟫ ≤ 1} := by
    ext x; obtain ⟨a, b, c, rfl⟩ := bv_surj x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_cleoAt0, mem_rhomboAt0, cut_bv]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, by linarith, h2, by linarith, h3, by linarith⟩, h4⟩
    · rintro ⟨⟨h1, -, h2, -, h3, -⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  have e2 : antoniusMid = rhomboAt0 ∩ {x | 1 ≤ ⟪cutN, x⟫ ∧ ⟪cutN, x⟫ ≤ 2} := by
    ext x; obtain ⟨a, b, c, rfl⟩ := bv_surj x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_antoniusMid, mem_rhomboAt0, cut_bv]
  have e3 : cleoFar = rhomboAt0 ∩ {x | 2 ≤ ⟪cutN, x⟫} := by
    ext x; obtain ⟨a, b, c, rfl⟩ := bv_surj x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_cleoFar, mem_rhomboAt0, cut_bv]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, h1, by linarith, h2, by linarith, h3⟩, h4⟩
    · rintro ⟨⟨-, h1, -, h2, -, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  have hN : cutN ≠ 0 := by
    intro h
    have := congrArg (fun v : R3 => v 2) h
    simp [cutN] at this
    linarith [one_lt_gold]
  have hN' : -cutN ≠ 0 := neg_ne_zero.2 hN
  have s1 : cleoAt0 ⊆ sol (fun _ : Unit => cutN) (fun _ => 1) := fun x hx _ => by
    rw [e1] at hx; exact hx.2
  have s2 : antoniusMid ⊆ sol (fun _ : Unit => -cutN) (fun _ => -1) := fun x hx _ => by
    rw [e2] at hx; show ⟪-cutN, x⟫ ≤ -1; rw [inner_neg_left]; linarith [hx.2.1]
  have s3 : antoniusMid ⊆ sol (fun _ : Unit => cutN) (fun _ => 2) := fun x hx _ => by
    rw [e2] at hx; exact hx.2.2
  have s4 : cleoFar ⊆ sol (fun _ : Unit => -cutN) (fun _ => -2) := fun x hx _ => by
    rw [e3] at hx; have h : 2 ≤ ⟪cutN, x⟫ := hx.2
    show ⟪-cutN, x⟫ ≤ -2; rw [inner_neg_left]; linarith
  refine ⟨e1, e2, e3, ?_, ?_, ?_, ?_⟩
  · rw [e1, e2, e3]
    ext x
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hx
      rcases le_total ⟪cutN, x⟫ 1 with h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      rcases le_total ⟪cutN, x⟫ 2 with h' | h'
      · exact Or.inl (Or.inr ⟨hx, h, h'⟩)
      · exact Or.inr ⟨hx, h'⟩
    · rintro ((⟨hx, -⟩ | ⟨hx, -⟩) | ⟨hx, -⟩) <;> exact hx
  · rw [Set.disjoint_left]
    intro x hx hy
    have h1 := lt_of_mem_interior_sol (interior_mono s1 hx) () hN
    have h2 := lt_of_mem_interior_sol (interior_mono s2 hy) () hN'
    rw [inner_neg_left] at h2
    linarith
  · rw [Set.disjoint_left]
    intro x hx hy
    have h1 := lt_of_mem_interior_sol (interior_mono s3 hx) () hN
    have h2 := lt_of_mem_interior_sol (interior_mono s4 hy) () hN'
    rw [inner_neg_left] at h2
    linarith
  · rw [Set.disjoint_left]
    intro x hx hy
    have h1 := lt_of_mem_interior_sol (interior_mono s1 hx) () hN
    have h2 := lt_of_mem_interior_sol (interior_mono s4 hy) () hN'
    rw [inner_neg_left] at h2
    linarith

end FacePyr
