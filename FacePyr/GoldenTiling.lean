/-
Aristotle's Pyramid (DICTO, paper #44), Corollary 3: the Cleo-Icos and Antonius fill space, two to one.

The paper: "Golden rhombohedra tile space by a lattice, so Cleo-Icos and Antonius fill space, two to one".

The golden rhombohedra `bv n₁ n₂ n₃ +ᵥ rhomboAt0` (`n ∈ ℤ³`, coordinates along `v₁, v₂, v₃` of `FacePyr/RhomboSplit.lean`)
tile space (`rhomboTiling`, by `mkTiling`: the coordinates are the linear forms `⟪coA, x⟫`, `⟪coB, x⟫`, `⟪coC, x⟫`),
and each is cut by `rhombo_split` into a Cleo-Icos at each sharp corner and Antonius in the middle (`splitTiling`).

* `cleo_antonius_fill`: a tiling of 3-space by convex polytopes whose tiles, three for each `n ∈ ℤ³`, are a translate
  of `Cleo`, a translate of `Antonius` and a translate of the point reflection `-Cleo`.

With Claude (Anthropic). No `sorry`.
-/
module

public import FacePyr.RhomboSplit
public import FacePyr.Fill

@[expose] public section

open Set
open scoped RealInnerProductSpace Pointwise

namespace FacePyr

open DehnCanon.Library (R3 sol inner3 IsPoly)
open DictoHeptahedraProof DictoNesting DictoNesting.Aristotle44 Packets

/-- The linear form giving the coordinate along `v₁`. -/
noncomputable def coA : R3 := !₂[-(2 - gold) / 2, 1 / 2, (gold - 1) / 2]
/-- The coordinate along `v₂`. -/
noncomputable def coB : R3 := !₂[-(2 - gold) / 2, -1 / 2, (gold - 1) / 2]
/-- The coordinate along `v₃`. -/
noncomputable def coC : R3 := !₂[gold - 1, 0, 0]

lemma coA_bv (a b c : ℝ) : ⟪coA, bv a b c⟫ = a := by
  have g2 := gold_sq
  rw [bv_eq, coA, inner3]; simp; linear_combination (a + b + c) / 2 * g2
lemma coB_bv (a b c : ℝ) : ⟪coB, bv a b c⟫ = b := by
  have g2 := gold_sq
  rw [bv_eq, coB, inner3]; simp; linear_combination (a + b + c) / 2 * g2
lemma coC_bv (a b c : ℝ) : ⟪coC, bv a b c⟫ = c := by
  have g2 := gold_sq
  rw [bv_eq, coC, inner3]; simp; linear_combination c * g2

/-- Normals of the lattice rhombohedra. -/
noncomputable def rN : Fin 6 → R3 := ![coA, -coA, coB, -coB, coC, -coC]
/-- Offsets of the rhombohedron `n`. -/
noncomputable def rB (n : ℤ × ℤ × ℤ) : Fin 6 → ℝ := ![n.1 + 1, -n.1, n.2.1 + 1, -n.2.1, n.2.2 + 1, -n.2.2]

lemma mem_rN (n : ℤ × ℤ × ℤ) (a b c : ℝ) : bv a b c ∈ sol rN (rB n) ↔
    (n.1 ≤ a ∧ a ≤ n.1 + 1) ∧ (n.2.1 ≤ b ∧ b ≤ n.2.1 + 1) ∧ (n.2.2 ≤ c ∧ c ≤ n.2.2 + 1) := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
    simp [rN, rB, inner_neg_left, coA_bv, coB_bv, coC_bv] at h0 h1 h2 h3 h4 h5
    exact ⟨⟨by linarith, h0⟩, ⟨by linarith, h2⟩, ⟨by linarith, h4⟩⟩
  · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩, ⟨h4, h5⟩⟩ k
    fin_cases k <;> simp [rN, rB, inner_neg_left, coA_bv, coB_bv, coC_bv] <;> linarith

lemma bv_cont : Continuous fun p : ℝ × ℝ × ℝ => bv p.1 p.2.1 p.2.2 := by
  unfold bv; fun_prop

lemma rB_bounded (n : ℤ × ℤ × ℤ) : Bornology.IsBounded (sol rN (rB n)) := by
  refine ((((isCompact_Icc (a := (n.1 : ℝ)) (b := n.1 + 1)).prod ((isCompact_Icc (a := (n.2.1 : ℝ))
    (b := n.2.1 + 1)).prod (isCompact_Icc (a := (n.2.2 : ℝ)) (b := n.2.2 + 1)))).image bv_cont).isBounded).subset ?_
  intro x hx
  obtain ⟨a, b, c, rfl⟩ := bv_surj x
  obtain ⟨ha, hb, hc⟩ := (mem_rN n a b c).1 hx
  exact ⟨(a, b, c), ⟨ha, hb, hc⟩, rfl⟩

lemma int_floor_mem (u : ℝ) : (⌊u⌋ : ℝ) ≤ u ∧ u ≤ ⌊u⌋ + 1 :=
  ⟨Int.floor_le u, (Int.lt_floor_add_one u).le⟩

/-- **The lattice of golden rhombohedra.** -/
noncomputable def rhomboTiling : ConvexTiling (ℤ × ℤ × ℤ) R3 :=
  mkTiling rN rB
    (fun k => by
      intro h
      have h1 := congrArg (fun v : R3 => ⟪v, bv 1 0 0⟫) h
      have h2 := congrArg (fun v : R3 => ⟪v, bv 0 1 0⟫) h
      have h3 := congrArg (fun v : R3 => ⟪v, bv 0 0 1⟫) h
      fin_cases k <;> simp [rN, inner_neg_left, coA_bv, coB_bv, coC_bv] at h1 h2 h3)
    rB_bounded
    (fun n => ⟨bv (n.1 + 1 / 2) (n.2.1 + 1 / 2) (n.2.2 + 1 / 2), fun k => by
      fin_cases k <;> simp [rN, rB, inner_neg_left, coA_bv, coB_bv, coC_bv] <;> linarith⟩)
    (fun x => by
      obtain ⟨a, b, c, rfl⟩ := bv_surj x
      obtain ⟨a1, a2⟩ := int_floor_mem a
      obtain ⟨b1, b2⟩ := int_floor_mem b
      obtain ⟨c1, c2⟩ := int_floor_mem c
      exact ⟨(⌊a⌋, ⌊b⌋, ⌊c⌋), (mem_rN _ a b c).2 ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩⟩)
    (fun ⟨p, q, r⟩ ⟨p', q', r'⟩ x hi hj => by
      obtain ⟨a, b, c, rfl⟩ := bv_surj x
      have i0 := hi 0; have i1 := hi 1; have i2 := hi 2; have i3 := hi 3; have i4 := hi 4; have i5 := hi 5
      have j0 := hj 0; have j1 := hj 1; have j2 := hj 2; have j3 := hj 3; have j4 := hj 4; have j5 := hj 5
      simp [rN, rB, inner_neg_left, coA_bv, coB_bv, coC_bv] at i0 i1 i2 i3 i4 i5 j0 j1 j2 j3 j4 j5
      rw [int_eq_of (u := a) (a := p) (a' := p') (by linarith) (by linarith) (by linarith) (by linarith),
        int_eq_of (u := b) (a := q) (a' := q') (by linarith) (by linarith) (by linarith) (by linarith),
        int_eq_of (u := c) (a := r) (a' := r') (by linarith) (by linarith) (by linarith) (by linarith)])
    (fun x => by
      refine ((Set.finite_Icc (⌊⟪coA, x⟫⌋ - 2) (⌊⟪coA, x⟫⌋ + 2)).prod
        ((Set.finite_Icc (⌊⟪coB, x⟫⌋ - 2) (⌊⟪coB, x⟫⌋ + 2)).prod
        (Set.finite_Icc (⌊⟪coC, x⟫⌋ - 2) (⌊⟪coC, x⟫⌋ + 2)))).subset ?_
      rintro ⟨p, q, r⟩ ⟨y, hy, hU⟩
      have i0 := hy 0; have i1 := hy 1; have i2 := hy 2; have i3 := hy 3; have i4 := hy 4; have i5 := hy 5
      obtain ⟨l0, r0⟩ := abs_lt.1 (hU 0)
      obtain ⟨l2, r2⟩ := abs_lt.1 (hU 2)
      obtain ⟨l4, r4⟩ := abs_lt.1 (hU 4)
      simp [rN, rB, inner_neg_left] at i0 i1 i2 i3 i4 i5 l0 r0 l2 r2 l4 r4
      exact ⟨int_near (u := ⟪coA, y⟫) (by linarith) (by linarith) (by linarith) (by linarith),
        int_near (u := ⟪coB, y⟫) (by linarith) (by linarith) (by linarith) (by linarith),
        int_near (u := ⟪coC, y⟫) (by linarith) (by linarith) (by linarith) (by linarith)⟩)

lemma rB_eq (n : ℤ × ℤ × ℤ) : sol rN (rB n) = bv n.1 n.2.1 n.2.2 +ᵥ rhomboAt0 := by
  ext x
  obtain ⟨a, b, c, rfl⟩ := bv_surj x
  have e : -bv n.1 n.2.1 n.2.2 + bv a b c = bv (a - n.1) (b - n.2.1) (c - n.2.2) := by simp only [bv]; module
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, e, mem_rhomboAt0, mem_rN]
  constructor
  · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩, ⟨h4, h5⟩⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- The three placed pieces of the rhombohedron `rhomboAt0`. -/
noncomputable def rPiece : Fin 3 → Set R3 := ![cleoAt0, antoniusMid, cleoFar]

lemma rPiece_union : rhomboAt0 = ⋃ j, rPiece j := by
  rw [rhombo_split.2.2.2.1]
  ext x; simp [rPiece, Fin.exists_fin_succ, or_assoc]

lemma rPiece_disj : Pairwise fun j j' => Disjoint (interior (rPiece j)) (interior (rPiece j')) := by
  obtain ⟨-, -, -, -, d1, d2, d3⟩ := rhombo_split
  intro j j' h
  fin_cases j <;> fin_cases j' <;> simp [rPiece] at h ⊢
  exacts [d1, d3, d1.symm, d2, d3.symm, d2.symm]

/-- The pieces of the rhombohedron `n`. -/
noncomputable def rQ (n : ℤ × ℤ × ℤ) (j : Fin 3) : Set R3 := bv n.1 n.2.1 n.2.2 +ᵥ rPiece j

lemma vadd_eq_image (t : R3) (S : Set R3) : t +ᵥ S = Homeomorph.addLeft t '' S := (Set.image_vadd).symm

lemma rQ_split (n : ℤ × ℤ × ℤ) : sol rN (rB n) = (⋃ j, rQ n j) ∧
    Pairwise fun j j' => Disjoint (interior (rQ n j)) (interior (rQ n j')) := by
  obtain ⟨h1, h2⟩ := split_image (Homeomorph.addLeft (bv n.1 n.2.1 n.2.2)) rPiece_union rPiece_disj
  refine ⟨?_, ?_⟩
  · rw [rB_eq, vadd_eq_image, h1]; simp only [rQ, vadd_eq_image]
  · simpa only [rQ, vadd_eq_image] using h2

lemma cleo_sol : Cleo = (1 / 4 : ℝ) • sol (nR VolA44Cleo.sA) (bR VolA44Cleo.sB) := rfl

lemma rQ_eq (n : ℤ × ℤ × ℤ) :
    rQ n 0 = AffineIsometryEquiv.constVAdd ℝ R3 (bv n.1 n.2.1 n.2.2 + (1 / 4 : ℝ) • rhomboDiag) ''
      ((1 / 4 : ℝ) • sol (nR VolA44Cleo.sA) (bR VolA44Cleo.sB)) ∧
    rQ n 1 = AffineIsometryEquiv.constVAdd ℝ R3 (bv n.1 n.2.1 n.2.2 + (1 / 2 : ℝ) • rhomboDiag) ''
      ((1 / 2 : ℝ) • sol (nR VolA44Antonius.sA) (bR VolA44Antonius.sB)) ∧
    rQ n 2 = negT (bv n.1 n.2.1 n.2.2 + (3 / 4 : ℝ) • rhomboDiag) ''
      ((1 / 4 : ℝ) • sol (nR VolA44Cleo.sA) (bR VolA44Cleo.sB)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x; simp [rQ, rPiece, cleoAt0, Cleo, Set.mem_vadd_set_iff_neg_vadd_mem,
      neg_add_eq_sub, Set.mem_smul_set_iff_inv_smul_mem₀]
    constructor <;> intro h <;> convert h using 2 <;> module
  · ext x; simp [rQ, rPiece, antoniusMid, Antonius, Set.mem_vadd_set_iff_neg_vadd_mem,
      neg_add_eq_sub, Set.mem_smul_set_iff_inv_smul_mem₀]
    constructor <;> intro h <;> convert h using 2 <;> module
  · rw [image_negT _ (by norm_num)]
    ext x
    simp only [rQ, rPiece, cleoFar, Cleo, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg,
      Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (1 / 4 : ℝ) ≠ 0), Set.mem_ofPred_eq,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    constructor <;> intro h <;> convert h using 2 <;> module

lemma rQ_sub (n : ℤ × ℤ × ℤ) (j : Fin 3) : rQ n j ⊆ sol rN (rB n) := by
  rw [(rQ_split n).1]; exact subset_iUnion (rQ n) j

lemma rQ_isPoly (n : ℤ × ℤ × ℤ) (j : Fin 3) : IsPoly (rQ n j) := by
  obtain ⟨e0, e1, e2⟩ := rQ_eq n
  have bd := (rB_bounded n).subset (rQ_sub n j)
  fin_cases j
  · exact ⟨bd, Fin _, inferInstance, _, _, e0.trans (image_similar_sol _ (by norm_num) _ _)⟩
  · exact ⟨bd, Fin _, inferInstance, _, _, e1.trans (image_similar_sol _ (by norm_num) _ _)⟩
  · exact ⟨bd, Fin _, inferInstance, _, _, e2.trans (image_similar_sol _ (by norm_num) _ _)⟩

lemma rQ_interior (n : ℤ × ℤ × ℤ) (j : Fin 3) : (interior (rQ n j)).Nonempty := by
  obtain ⟨e0, e1, e2⟩ := rQ_eq n
  have hC : (interior (sol (nR VolA44Cleo.sA) (bR VolA44Cleo.sB))).Nonempty := interior_sol_nonempty 0 fun k => by
    simp only [inner_zero_right, bR]; fin_cases k <;> simp [VolA44Cleo.sB, ev] <;> linarith [one_lt_gold]
  have hA : (interior (sol (nR VolA44Antonius.sA) (bR VolA44Antonius.sB))).Nonempty :=
    interior_sol_nonempty 0 fun k => by
      simp only [inner_zero_right, bR]; fin_cases k <;> simp [VolA44Antonius.sB, ev] <;> linarith [one_lt_gold]
  fin_cases j
  · exact similar_interior ⟨_, _, by norm_num, e0⟩ hC
  · exact similar_interior ⟨_, _, by norm_num, e1⟩ hA
  · exact similar_interior ⟨_, _, by norm_num, e2⟩ hC

/-- **Corollary 3: the Cleo-Icos and Antonius fill space, two to one.** Some tiling of 3-space by convex polytopes has,
for each `n ∈ ℤ³`, the three tiles `⟨n, 0⟩`, `⟨n, 1⟩`, `⟨n, 2⟩`: a translate of `Cleo`, a translate of `Antonius` and a
translate of the point reflection `-Cleo` (the golden rhombohedra of a lattice, each cut by `rhombo_split`). -/
theorem cleo_antonius_fill : ∃ T : ConvexTiling (Σ _ : ℤ × ℤ × ℤ, Fin 3) R3, ∀ n : ℤ × ℤ × ℤ,
    (∃ t : R3, T.P ⟨n, 0⟩ = t +ᵥ Cleo) ∧ (∃ t : R3, T.P ⟨n, 1⟩ = t +ᵥ Antonius) ∧
    (∃ t : R3, T.P ⟨n, 2⟩ = t +ᵥ -Cleo) := by
  refine ⟨splitTiling rhomboTiling rQ rQ_isPoly rQ_interior (fun n => (rQ_split n).1) (fun n => (rQ_split n).2),
    fun n => ⟨⟨bv n.1 n.2.1 n.2.2 + (1 / 4 : ℝ) • rhomboDiag, ?_⟩, ⟨bv n.1 n.2.1 n.2.2 + (1 / 2 : ℝ) • rhomboDiag, ?_⟩,
      ⟨bv n.1 n.2.1 n.2.2 + (3 / 4 : ℝ) • rhomboDiag, ?_⟩⟩⟩
  · show rQ n 0 = _
    simp only [rQ, rPiece, cleoAt0, Matrix.cons_val_zero, vadd_vadd]
  · show rQ n 1 = _
    simp only [rQ, rPiece, antoniusMid, Matrix.cons_val_one, Matrix.cons_val_zero, vadd_vadd]
  · show rQ n 2 = _
    simp only [rQ, rPiece, cleoFar, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, vadd_vadd]

end FacePyr
