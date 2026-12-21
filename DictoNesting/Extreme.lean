module

public import DictoNesting.Growth
public import DictoNesting.Kinds

@[expose] public section

/-!
# The growth rule on solids, through their corners (extreme points) (roadmap L5, paper #80)

DICTO's rule is defined on a solid: a face through every corner. Here a corner is an extreme point, and
`growthS S = {x | v · x ≤ v · v for every extreme point v of S}`.

* `growthS_smul`: `T(c S) = c T(S)` (`c > 0`; linear maps carry extreme points to extreme points, Mathlib
  `image_extremePoints`).
* `extremePoints_sol`: for an exact solid with a fan certificate, whose listed corners lie in it and add up to `0` (so the
  centre is in their hull), and each of which lies on three face planes with independent normals, the extreme points are
  exactly the listed corners: the solid is the hull of its corners (fan cover), every extreme point of a hull is one of the
  points (Mathlib `extremePoints_convexHull_subset`), and a point that is the only point of the solid on three independent
  face planes is extreme.
* `growthS_eq`: so `T(S)` is the rule on the listed corners (`growth`), and the chains of `Chains/*` are chains of `T` on
  solids.

With Claude (Anthropic). DICTO's roadmap, 11 Dec 2026.
-/

namespace DictoNesting

open MeasureTheory Set DehnCanon.Library DictoHeptahedraProof
open scoped RealInnerProductSpace Pointwise

/-- DICTO's growth rule on a solid: a face through every corner (extreme point). -/
def growthS (S : Set R3) : Set R3 := {x | ∀ v ∈ S.extremePoints ℝ, ⟪v, x⟫ ≤ ⟪v, v⟫}

lemma growthS_eq_growth {n : ℕ} {S : Set R3} {f : Fin n → R3} (h : S.extremePoints ℝ = Set.range f) :
    growthS S = growth f := by
  ext x; simp only [growthS, growth, h, Set.mem_range, Set.mem_ofPred_eq, forall_exists_index, forall_apply_eq_imp_iff]

lemma extremePoints_smul {c : ℝ} (hc : c ≠ 0) (S : Set R3) : (c • S).extremePoints ℝ = c • S.extremePoints ℝ := by
  have h := image_extremePoints (𝕜 := ℝ) (LinearEquiv.smulOfNeZero ℝ R3 c hc) S
  have e : ∀ X : Set R3, (LinearEquiv.smulOfNeZero ℝ R3 c hc) '' X = c • X := fun X => by
    ext y; simp [Set.mem_smul_set]
  rw [e, e] at h; exact h.symm

lemma growthS_smul {c : ℝ} (hc : 0 < c) (S : Set R3) : growthS (c • S) = c • growthS S := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  unfold growthS
  rw [extremePoints_smul hc.ne']
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h v hv
    have := h (c • v) (Set.smul_mem_smul_set hv)
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right] at this
    rw [real_inner_smul_right]
    rw [inv_mul_le_iff₀ hc]; nlinarith [mul_pos hc hc]
  · intro h w hw
    obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.1 hw
    have := h v hv
    rw [real_inner_smul_right, inv_mul_le_iff₀ hc] at this
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
    nlinarith

lemma dot3_cross_identity (a b c w : Fin 3 → ℝ) :
    trip a b c • w = dot3 a w • cross3 b c + dot3 b w • cross3 c a + dot3 c w • cross3 a b := by
  funext i; fin_cases i <;> simp [trip, dot3, cross3] <;> ring

/-- A vector orthogonal to three independent vectors is zero. -/
lemma eq_zero_of_dots {a b c w : Fin 3 → ℝ} (hd : trip a b c ≠ 0) (h1 : dot3 a w = 0) (h2 : dot3 b w = 0)
    (h3 : dot3 c w = 0) : w = 0 := by
  have := dot3_cross_identity a b c w
  rw [h1, h2, h3, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at this
  exact (smul_eq_zero.1 this).resolve_left hd

/-- `evV` as an additive map. -/
noncomputable def evVHom : ZV →+ (Fin 3 → ℝ) where
  toFun := evV
  map_zero' := by funext i; fin_cases i <;> simp [evV, ev]
  map_add' u v := by funext i; fin_cases i <;> simp [evV, ev] <;> ring

lemma inner_toR3_left (a : Fin 3 → ℝ) (x : R3) : ⟪toR3 a, x⟫ = dot3 a (WithLp.ofLp x) := by
  rw [inner_eq_dot3]; rfl

lemma convex_sol {n : ℕ} (a : Fin n → R3) (b : Fin n → ℝ) : Convex ℝ (sol a b) := by
  intro x hx y hy p q hp hq hpq j
  simp only [inner_add_right, real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (hx j) hp; have h2 := mul_le_mul_of_nonneg_left (hy j) hq
  have : p * b j + q * b j = b j := by rw [← add_mul, hpq, one_mul]
  linarith

/-- **The extreme points of a certified exact solid are its listed corners.** -/
theorem extremePoints_sol {nF nP : ℕ} {A : Fin nF → ZV} {B : Fin nF → ZP} {P : Fin nP → ZV}
    {L : Fin nF → List (Fin nP)} {g : Fin nF → ℕ → Fin nF} {μn : Fin nF → ℕ → ZP} {μd : ℕ} (h : ZFan A B P L g μn μd)
    (hin : ∀ k, ∀ i, zpNonneg (zpSub (B i) (zvDot (A i) (P k))) = true) (hnP : 0 < nP)
    (hsum : ∑ k, P k = ((0, 0), (0, 0), (0, 0)))
    (tri : Fin nP → Fin nF × Fin nF × Fin nF)
    (htight : ∀ k, zvDot (A (tri k).1) (P k) = B (tri k).1 ∧ zvDot (A (tri k).2.1) (P k) = B (tri k).2.1 ∧
      zvDot (A (tri k).2.2) (P k) = B (tri k).2.2)
    (hind : ∀ k, zdetNZ ![A (tri k).1, A (tri k).2.1, A (tri k).2.2] = true) :
    (sol (nR A) (bR B)).extremePoints ℝ = Set.range (zcorn P) := by
  have hc := fanCert_of_zfan h
  have hPin : ∀ k, zcorn P k ∈ sol (nR A) (bR B) := by
    intro k i
    have := ev_nonneg (hin k i); rw [ev_sub] at this
    simp only [zcorn, nR, bR]; rw [inner_toR3_evV, fLin_evV]; linarith
  have h0 : (0 : R3) ∈ convexHull ℝ (Set.range (zcorn P)) := by
    have hs : ∑ k, zcorn P k = 0 := by
      have e : ∑ k, zcorn P k = toR3 (evVHom (∑ k, P k)) := by
        simp only [zcorn, map_sum]; rfl
      rw [e, hsum]
      have : evVHom ((0, 0), (0, 0), (0, 0)) = 0 := by
        show evVHom 0 = 0; exact map_zero _
      rw [this, map_zero]
    have := Finset.centerMass_mem_convexHull (R := ℝ) (t := Finset.univ) (w := fun _ => (1 : ℝ))
      (z := zcorn P) (fun _ _ => zero_le_one) (by simp [Finset.card_univ]; exact_mod_cast hnP)
      (fun k _ => Set.mem_range_self k)
    simpa [Finset.centerMass, hs] using this
  have hhull : sol (nR A) (bR B) = convexHull ℝ (Set.range (zcorn P)) := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [sol_eq_preimage] at hx
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 (polyP_sub hc hx)
      obtain ⟨h1, h2⟩ := mem_fanIdx.1 ht
      obtain ⟨α, β, γ, hα, hβ, hγ, hs, hx'⟩ := hxt
      have hv : ∀ k < (L t.1).length, toR3 (evV (zfc P L t.1 k)) ∈ convexHull ℝ (Set.range (zcorn P)) := by
        intro k hk
        obtain ⟨i, hi⟩ := zfc_mem P L t.1 hk
        exact subset_convexHull ℝ _ ⟨i, by rw [hi]; rfl⟩
      have cv := convex_convexHull ℝ (Set.range (zcorn P))
      have hmem := cv.sum_mem (t := Finset.univ) (w := ![α, β, γ, 1 - α - β - γ])
        (z := ![toR3 (evV (zfc P L t.1 0)), toR3 (evV (zfc P L t.1 t.2)), toR3 (evV (zfc P L t.1 (t.2 + 1))), (0 : R3)])
        (by intro i _; fin_cases i <;> simp <;> (try linarith)) (by simp [Fin.sum_univ_four]; try ring)
        (by intro i _; fin_cases i <;> simp [hv 0 (by omega), hv t.2 (by omega), hv (t.2 + 1) (by omega), h0])
      convert hmem using 1
      have : x = toR3 (WithLp.ofLp x) := by simp [toR3]
      rw [this, hx']; simp [Fin.sum_univ_four, map_add, map_smul]
    · exact convexHull_min (Set.range_subset_iff.2 hPin) (convex_sol _ _)
  apply Set.Subset.antisymm
  · rw [hhull]; exact extremePoints_convexHull_subset
  · rintro _ ⟨k, rfl⟩
    refine ⟨hPin k, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, hx⟩ := hseg
    have tight : ∀ j, zvDot (A j) (P k) = B j → ⟪nR A j, x₁⟫ = bR B j := by
      intro j hj
      have e : ⟪nR A j, zcorn P k⟫ = bR B j := by
        simp only [zcorn, nR, bR]; rw [inner_toR3_evV, fLin_evV, hj]
      have h1 := hx₁ j; have h2 := hx₂ j
      rw [← hx, inner_add_right, real_inner_smul_right, real_inner_smul_right] at e
      apply le_antisymm h1
      have h3 := mul_le_mul_of_nonneg_left h2 hb.le
      have h4 : a * bR B j + b * bR B j = bR B j := by rw [← add_mul, hab, one_mul]
      have h5 : a * bR B j ≤ a * ⟪nR A j, x₁⟫ := by linarith
      exact le_of_mul_le_mul_left h5 ha
    have plane0 : ∀ j, zvDot (A j) (P k) = B j →
        dot3 (evV (A j)) (WithLp.ofLp x₁ - WithLp.ofLp (zcorn P k)) = 0 := by
      intro j hj
      have e1 := tight j hj
      have e2 : ⟪nR A j, zcorn P k⟫ = bR B j := by
        simp only [zcorn, nR, bR]; rw [inner_toR3_evV, fLin_evV, hj]
      simp only [nR, bR, inner_toR3_left] at e1 e2
      have hd : ∀ u w : Fin 3 → ℝ, dot3 (evV (A j)) (u - w) = dot3 (evV (A j)) u - dot3 (evV (A j)) w := by
        intro u w; simp [dot3]; ring
      rw [hd]; linarith
    obtain ⟨t1, t2, t3⟩ := htight k
    have hd : trip (evV (A (tri k).1)) (evV (A (tri k).2.1)) (evV (A (tri k).2.2)) ≠ 0 := by
      rw [trip_evV]
      have h' := hind k
      simp only [zdetNZ, Bool.or_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h'
      rcases h' with h' | h'
      · exact (ev_pos h').ne'
      · have := ev_pos h'; rw [ev_zpNeg] at this; linarith
    have hw := eq_zero_of_dots hd (plane0 _ t1) (plane0 _ t2) (plane0 _ t3)
    have := sub_eq_zero.1 hw
    simpa using congrArg (WithLp.toLp 2) this

/-- **On a certified solid, the rule on solids is the rule on its listed corners.** -/
theorem growthS_sol {nF nP : ℕ} {A : Fin nF → ZV} {B : Fin nF → ZP} {P : Fin nP → ZV}
    {L : Fin nF → List (Fin nP)} {g : Fin nF → ℕ → Fin nF} {μn : Fin nF → ℕ → ZP} {μd : ℕ} (h : ZFan A B P L g μn μd)
    (hin : ∀ k, ∀ i, zpNonneg (zpSub (B i) (zvDot (A i) (P k))) = true) (hnP : 0 < nP)
    (hsum : ∑ k, P k = ((0, 0), (0, 0), (0, 0)))
    (tri : Fin nP → Fin nF × Fin nF × Fin nF)
    (htight : ∀ k, zvDot (A (tri k).1) (P k) = B (tri k).1 ∧ zvDot (A (tri k).2.1) (P k) = B (tri k).2.1 ∧
      zvDot (A (tri k).2.2) (P k) = B (tri k).2.2)
    (hind : ∀ k, zdetNZ ![A (tri k).1, A (tri k).2.1, A (tri k).2.2] = true) :
    growthS (sol (nR A) (bR B)) = growth (zcorn P) :=
  growthS_eq_growth (extremePoints_sol h hin hnP hsum tri htight hind)

/-- **A certified exact solid is the hull of its listed corners** (its corners lie in it and add up to `0`). -/
theorem sol_eq_convexHull {nF nP : ℕ} {A : Fin nF → ZV} {B : Fin nF → ZP} {P : Fin nP → ZV}
    {L : Fin nF → List (Fin nP)} {g : Fin nF → ℕ → Fin nF} {μn : Fin nF → ℕ → ZP} {μd : ℕ} (h : ZFan A B P L g μn μd)
    (hin : ∀ k, ∀ i, zpNonneg (zpSub (B i) (zvDot (A i) (P k))) = true) (hnP : 0 < nP)
    (hsum : ∑ k, P k = ((0, 0), (0, 0), (0, 0))) :
    sol (nR A) (bR B) = convexHull ℝ (Set.range (zcorn P)) := by
  have hc := fanCert_of_zfan h
  have hPin : ∀ k, zcorn P k ∈ sol (nR A) (bR B) := by
    intro k i
    have := ev_nonneg (hin k i); rw [ev_sub] at this
    simp only [zcorn, nR, bR]; rw [inner_toR3_evV, fLin_evV]; linarith
  have h0 : (0 : R3) ∈ convexHull ℝ (Set.range (zcorn P)) := by
    have hs : ∑ k, zcorn P k = 0 := by
      have e : ∑ k, zcorn P k = toR3 (evVHom (∑ k, P k)) := by
        simp only [zcorn, map_sum]; rfl
      rw [e, hsum]
      have : evVHom ((0, 0), (0, 0), (0, 0)) = 0 := by
        show evVHom 0 = 0; exact map_zero _
      rw [this, map_zero]
    have := Finset.centerMass_mem_convexHull (R := ℝ) (t := Finset.univ) (w := fun _ => (1 : ℝ))
      (z := zcorn P) (fun _ _ => zero_le_one) (by simp [Finset.card_univ]; exact_mod_cast hnP)
      (fun k _ => Set.mem_range_self k)
    simpa [Finset.centerMass, hs] using this
  apply Set.Subset.antisymm
  · intro x hx
    rw [sol_eq_preimage] at hx
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 (polyP_sub hc hx)
    obtain ⟨h1, h2⟩ := mem_fanIdx.1 ht
    obtain ⟨α, β, γ, hα, hβ, hγ, hs, hx'⟩ := hxt
    have hv : ∀ k < (L t.1).length, toR3 (evV (zfc P L t.1 k)) ∈ convexHull ℝ (Set.range (zcorn P)) := by
      intro k hk
      obtain ⟨i, hi⟩ := zfc_mem P L t.1 hk
      exact subset_convexHull ℝ _ ⟨i, by rw [hi]; rfl⟩
    have cv := convex_convexHull ℝ (Set.range (zcorn P))
    have hmem := cv.sum_mem (t := Finset.univ) (w := ![α, β, γ, 1 - α - β - γ])
      (z := ![toR3 (evV (zfc P L t.1 0)), toR3 (evV (zfc P L t.1 t.2)), toR3 (evV (zfc P L t.1 (t.2 + 1))), (0 : R3)])
      (by intro i _; fin_cases i <;> simp <;> (try linarith)) (by simp [Fin.sum_univ_four]; try ring)
      (by intro i _; fin_cases i <;> simp [hv 0 (by omega), hv t.2 (by omega), hv (t.2 + 1) (by omega), h0])
    convert hmem using 1
    have : x = toR3 (WithLp.ofLp x) := by simp [toR3]
    rw [this, hx']; simp [Fin.sum_univ_four, map_add, map_smul]
  · exact convexHull_min (Set.range_subset_iff.2 hPin) (convex_sol _ _)

end DictoNesting
