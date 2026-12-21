module

public import DictoNesting.VolZ

@[expose] public section

/-!
# Polars of exact solids (roadmap L5)

The polar of a set `K` of space is `K° = {y | x · y ≤ 1 for every x ∈ K}`.

* `polar_anti`: polars reverse inclusion (a nest turned inside out); `polar_smul`: `(c K)° = c⁻¹ K°` (`c > 0`).
* `polar_sol_z`: for an exact `ℤ[φ]` solid with a kernel-checked fan certificate (`VolZ`), whose listed corners lie in it,
  the polar is the solid cut by its corners: `K° = {y | p · y ≤ 1 for every corner p}` (the solid is the union of its fan
  tetrahedra from the origin, so each of its points is a combination of corners with weights adding to at most 1).
* `corners_eq_smul_sol`: that solid equals `c · sol(A', B')` for another exact solid, when every corner is a positive
  multiple of a face plane `A'ⱼ / (c B'ⱼ)` and every face plane is reached (a kernel-checked matching).

So `polar_eq_smul`: the polar of one station is another station, scaled by an exact factor in `ℚ(√5)`.

With Claude (Anthropic). DICTO's roadmap, 11 Dec 2026.
-/

namespace DictoNesting

open MeasureTheory Set DehnCanon.Library DictoHeptahedraProof
open scoped RealInnerProductSpace Pointwise

/-- The polar of a set. -/
def polar (K : Set R3) : Set R3 := {y | ∀ x ∈ K, ⟪x, y⟫ ≤ 1}

lemma polar_anti {K L : Set R3} (h : K ⊆ L) : polar L ⊆ polar K := fun y hy x hx => hy x (h hx)

lemma polar_smul {c : ℝ} (hc : 0 < c) (K : Set R3) : polar (c • K) = c⁻¹ • polar K := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'), inv_inv]
  simp only [polar, Set.mem_ofPred_eq]
  constructor
  · intro h x hx
    have := h (c • x) (Set.smul_mem_smul_set hx)
    rw [real_inner_smul_left] at this
    rw [real_inner_smul_right]; exact this
  · intro h x hx
    obtain ⟨x', hx', rfl⟩ := hx
    have := h x' hx'
    rw [real_inner_smul_right] at this
    show ⟪c • x', y⟫ ≤ 1
    rw [real_inner_smul_left]; exact this

lemma inner_eq_dot3 (x y : R3) : ⟪x, y⟫ = dot3 (WithLp.ofLp x) (WithLp.ofLp y) := by
  have hx : x = toR3 (WithLp.ofLp x) := by simp [toR3]
  have hy : y = toR3 (WithLp.ofLp y) := by simp [toR3]
  rw [hx, hy, inner_toR3]; simp [dot3, toR3]

lemma zfc_mem {nF nP : ℕ} (P : Fin nP → ZV) (L : Fin nF → List (Fin nP)) (j : Fin nF) {k : ℕ}
    (hk : k < (L j).length) : ∃ i, zfc P L j k = P i := by
  have hk' : k % (L j).length < (L j).length := Nat.mod_lt _ (by omega)
  refine ⟨(L j)[k % (L j).length], ?_⟩
  simp [zfc, List.getElem?_eq_getElem hk']

/-- **The polar of an exact solid is the solid cut by its corners.** -/
theorem polar_sol_z {nF nP : ℕ} {A : Fin nF → ZV} {B : Fin nF → ZP} {P : Fin nP → ZV} {L : Fin nF → List (Fin nP)}
    {g : Fin nF → ℕ → Fin nF} {μn : Fin nF → ℕ → ZP} {μd : ℕ} (h : ZFan A B P L g μn μd)
    (hin : ∀ k, ∀ i, zpNonneg (zpSub (B i) (zvDot (A i) (P k))) = true) :
    polar (sol (nR A) (bR B)) = {y | ∀ k, ⟪toR3 (evV (P k)), y⟫ ≤ 1} := by
  ext y; constructor
  · intro hy k
    refine hy _ fun i => ?_
    have := ev_nonneg (hin k i)
    rw [ev_sub] at this
    simp only [nR, bR]; rw [inner_toR3_evV, fLin_evV]; linarith
  · intro hy x hx
    have hc := fanCert_of_zfan h
    rw [sol_eq_preimage] at hx
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 (polyP_sub hc hx)
    obtain ⟨h1, h2⟩ := mem_fanIdx.1 ht
    obtain ⟨α, β, γ, hα, hβ, hγ, hs, hx'⟩ := hxt
    have hv : ∀ k < (L t.1).length, dot3 (evV (zfc P L t.1 k)) (WithLp.ofLp y) ≤ 1 := by
      intro k hk
      obtain ⟨i, hi⟩ := zfc_mem P L t.1 hk
      have := hy i
      rw [inner_eq_dot3] at this
      rw [hi]; simpa [toR3] using this
    have e0 := hv 0 (by omega); have e1 := hv t.2 (by omega); have e2 := hv (t.2 + 1) (by omega)
    rw [inner_eq_dot3, hx']
    have hd : ∀ (u w z : Fin 3 → ℝ), dot3 (α • u + β • w + γ • z) (WithLp.ofLp y) =
        α * dot3 u (WithLp.ofLp y) + β * dot3 w (WithLp.ofLp y) + γ * dot3 z (WithLp.ofLp y) := by
      intro u w z; simp [dot3]; ring
    rw [hd]
    nlinarith [mul_le_mul_of_nonneg_left e0 hα, mul_le_mul_of_nonneg_left e1 hβ, mul_le_mul_of_nonneg_left e2 hγ]

/-- **The solid cut by the corners is a scaled exact solid**, from a kernel-checked matching of corners to face planes:
`(cn · B'_{σ k}) P_k = cd A'_{σ k}`, every face plane reached. Then the solid is `(ev cn / cd) · sol(A', B')`. -/
theorem corners_eq_smul_sol {nP nF' : ℕ} (P : Fin nP → ZV) {A' : Fin nF' → ZV} {B' : Fin nF' → ZP} (cn : ZP) (cd : ℕ)
    (σ : Fin nP → Fin nF') (hcn : zpPos cn = true) (hcd : 0 < cd) (hB : ∀ j, zpPos (B' j) = true)
    (hcert : ∀ k, zvSmul (zpMul cn (B' (σ k))) (P k) = zvSmul ((cd : ℤ), 0) (A' (σ k)))
    (hsurj : ∀ j, ∃ k, σ k = j) :
    {y | ∀ k, ⟪toR3 (evV (P k)), y⟫ ≤ 1} = (ev cn / cd) • sol (nR A') (bR B') := by
  have hc : 0 < ev cn / cd := div_pos (ev_pos hcn) (by exact_mod_cast hcd)
  have hcd' : (0 : ℝ) < cd := by exact_mod_cast hcd
  have key : ∀ k (y : R3), (ev cn * ev (B' (σ k))) * ⟪toR3 (evV (P k)), y⟫ = cd * ⟪toR3 (evV (A' (σ k))), y⟫ := by
    intro k y
    have e := congrArg evV (hcert k)
    rw [evV_smul, evV_smul, ev_mul] at e
    have hd : ev ((cd : ℤ), 0) = (cd : ℝ) := by simp [ev]
    rw [hd] at e
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← map_smul, ← map_smul, e]
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp only [Set.mem_ofPred_eq, sol, nR, bR, real_inner_smul_right]
  constructor
  · intro hy j
    obtain ⟨k, rfl⟩ := hsurj j
    have := key k y; have hk := hy k
    have hb := ev_pos (hB (σ k)); have hcp := ev_pos hcn
    rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (ev_pos hcn)]
    have := mul_le_mul_of_nonneg_left hk (mul_pos hcp hb).le
    nlinarith [mul_pos hcp hb]
  · intro hy k
    have := key k y; have hk := hy (σ k)
    have hb := ev_pos (hB (σ k)); have hcp := ev_pos hcn
    rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (ev_pos hcn)] at hk
    nlinarith [mul_pos hcp hb]

/-- **The polar of one exact solid is another, scaled.** -/
theorem polar_eq_smul {nF nP nF' : ℕ} {A : Fin nF → ZV} {B : Fin nF → ZP} {P : Fin nP → ZV}
    {L : Fin nF → List (Fin nP)} {g : Fin nF → ℕ → Fin nF} {μn : Fin nF → ℕ → ZP} {μd : ℕ} (h : ZFan A B P L g μn μd)
    (hin : ∀ k, ∀ i, zpNonneg (zpSub (B i) (zvDot (A i) (P k))) = true)
    {A' : Fin nF' → ZV} {B' : Fin nF' → ZP} (cn : ZP) (cd : ℕ) (σ : Fin nP → Fin nF') (hcn : zpPos cn = true)
    (hcd : 0 < cd) (hB : ∀ j, zpPos (B' j) = true)
    (hcert : ∀ k, zvSmul (zpMul cn (B' (σ k))) (P k) = zvSmul ((cd : ℤ), 0) (A' (σ k)))
    (hsurj : ∀ j, ∃ k, σ k = j) :
    polar (sol (nR A) (bR B)) = (ev cn / cd) • sol (nR A') (bR B') := by
  rw [polar_sol_z h hin, corners_eq_smul_sol P cn cd σ hcn hcd hB hcert hsurj]

end DictoNesting
