module

public import DictoNesting.Polar

@[expose] public section

/-!
# DICTO's growth rule (paper #80, The Gains of DICTO's Growth Rule; roadmap L5)

DICTO's growth rule of Universal PiTet (#38) puts a face through every corner `v` of a solid, square to the line from the
centre: `T(S) = {x | v · x ≤ v · v for every corner v}` (`growth`, on the list of corners).

* `growth_smul`: `T(c S) = c T(S)` (`c > 0`): the rule commutes with scaling.
* `growth_eq_smul_polar`: when every corner of an exact solid lies on one sphere, `|v|² = ρ`, the rule is the polar
  reciprocation in that sphere: `T(S) = ρ S°` (`polar_sol_z`).
* With the polar pairs of L5 (`polar(X) = c Y`, `polar(Y) = c' X`) and corners on spheres `ρ_X`, `ρ_Y`:
  `T(X) = ρ_X c · Y` and `T(ρ_X c · Y) = (ρ_X c ρ_Y c') · X`: the chain closes in two steps with gain
  `g = ρ_X ρ_Y c c'` (#80's main theorem, `(R'/R)²`), written out for the Platonic solids in `GrowthPlatonic`.

With Claude (Anthropic). DICTO's roadmap, 11 Dec 2026.
-/

namespace DictoNesting

open MeasureTheory Set DehnCanon.Library DictoHeptahedraProof
open scoped RealInnerProductSpace Pointwise

/-- The growth rule on a list of corners. -/
def growth {n : ℕ} (P : Fin n → R3) : Set R3 := {x | ∀ k, ⟪P k, x⟫ ≤ ⟪P k, P k⟫}

lemma growth_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (P : Fin n → R3) : growth (c • P) = c • growth P := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp only [growth, Set.mem_ofPred_eq, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
  refine forall_congr' fun k => ?_
  constructor
  · intro h
    have : c⁻¹ * (c * ⟪P k, x⟫) ≤ c⁻¹ * (c * (c * ⟪P k, P k⟫)) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc.le)
    calc c⁻¹ * ⟪P k, x⟫ = c⁻¹ * (c⁻¹ * (c * ⟪P k, x⟫)) := by field_simp
      _ ≤ c⁻¹ * (c⁻¹ * (c * (c * ⟪P k, P k⟫))) := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hc.le)
      _ = ⟪P k, P k⟫ := by field_simp
  · intro h
    have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg hc.le hc.le)
    calc c * ⟪P k, x⟫ = (c * c) * (c⁻¹ * ⟪P k, x⟫) := by field_simp
      _ ≤ (c * c) * ⟪P k, P k⟫ := h2
      _ = c * (c * ⟪P k, P k⟫) := by ring

/-- The real corners of exact data. -/
noncomputable def zcorn {n : ℕ} (P : Fin n → ZV) : Fin n → R3 := fun k => toR3 (evV (P k))

/-- **On a sphere, the growth rule is polar reciprocation**: `T(S) = ρ S°`. -/
theorem growth_eq_smul_polar {nF nP : ℕ} {A : Fin nF → ZV} {B : Fin nF → ZP} {P : Fin nP → ZV}
    {L : Fin nF → List (Fin nP)} {g : Fin nF → ℕ → Fin nF} {μn : Fin nF → ℕ → ZP} {μd : ℕ} (h : ZFan A B P L g μn μd)
    (hin : ∀ k, ∀ i, zpNonneg (zpSub (B i) (zvDot (A i) (P k))) = true) (ρ : ZP) (hρ : zpPos ρ = true)
    (hsph : ∀ k, zvDot (P k) (P k) = ρ) :
    growth (zcorn P) = ev ρ • polar (sol (nR A) (bR B)) := by
  rw [polar_sol_z h hin]
  have hr := ev_pos hρ
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [growth, zcorn, Set.mem_ofPred_eq, real_inner_smul_right]
  refine forall_congr' fun k => ?_
  rw [show ⟪toR3 (evV (P k)), toR3 (evV (P k))⟫ = ev ρ by rw [inner_toR3_evV, fLin_evV, hsph k]]
  constructor
  · intro h1
    rw [inv_mul_le_iff₀ hr]; linarith
  · intro h1
    rw [inv_mul_le_iff₀ hr] at h1; linarith

/-- **One step of the growth rule, by matching planes**: if every new plane `p · x ≤ |p|²` is a positive multiple of a face
plane of `sol(A', B')` scaled by `λ = cn / cd`, i.e. `(cn B'_{σ k}) p_k = (cd |p_k|²) A'_{σ k}`, and every face plane is
reached, then `T(P) = λ · sol(A', B')`. (No sphere and no polar needed: this is the step of a chain of any period.) -/
theorem growth_eq_smul_sol {nP nF' : ℕ} (P : Fin nP → ZV) {A' : Fin nF' → ZV} {B' : Fin nF' → ZP} (cn : ZP) (cd : ℕ)
    (σ : Fin nP → Fin nF') (hcn : zpPos cn = true) (hcd : 0 < cd) (hB : ∀ j, zpPos (B' j) = true)
    (hp : ∀ k, zpPos (zvDot (P k) (P k)) = true)
    (hcert : ∀ k, zvSmul (zpMul cn (B' (σ k))) (P k) = zvSmul (zpMul ((cd : ℤ), 0) (zvDot (P k) (P k))) (A' (σ k)))
    (hsurj : ∀ j, ∃ k, σ k = j) :
    growth (zcorn P) = (ev cn / cd) • sol (nR A') (bR B') := by
  have hcd' : (0 : ℝ) < cd := by exact_mod_cast hcd
  have hc : 0 < ev cn / cd := div_pos (ev_pos hcn) hcd'
  have key : ∀ k (y : R3), (ev cn * ev (B' (σ k))) * ⟪toR3 (evV (P k)), y⟫ =
      (cd * ev (zvDot (P k) (P k))) * ⟪toR3 (evV (A' (σ k))), y⟫ := by
    intro k y
    have e := congrArg evV (hcert k)
    rw [evV_smul, evV_smul, ev_mul, ev_mul] at e
    have hd : ev ((cd : ℤ), 0) = (cd : ℝ) := by simp [ev]
    rw [hd] at e
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← map_smul, ← map_smul, e]
  have hpp : ∀ k, ⟪toR3 (evV (P k)), toR3 (evV (P k))⟫ = ev (zvDot (P k) (P k)) := fun k => by
    rw [inner_toR3_evV, fLin_evV]
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp only [growth, zcorn, Set.mem_ofPred_eq, sol, nR, bR, real_inner_smul_right, hpp]
  constructor
  · intro hy j
    obtain ⟨k, rfl⟩ := hsurj j
    have := key k y; have hk := hy k
    have hb := ev_pos (hB (σ k)); have hcp := ev_pos hcn; have hpk := ev_pos (hp k)
    rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ hcp]
    have h1 := mul_le_mul_of_nonneg_left hk (mul_pos hcp hb).le
    have h2 : 0 < cd * ev (zvDot (P (σ k |> fun _ => k)) (P k)) := by simpa using mul_pos hcd' hpk
    nlinarith [mul_pos hcd' hpk]
  · intro hy k
    have := key k y; have hk := hy (σ k)
    have hb := ev_pos (hB (σ k)); have hcp := ev_pos hcn; have hpk := ev_pos (hp k)
    rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ hcp] at hk
    have h1 := mul_le_mul_of_nonneg_left hk (mul_pos hcd' hpk).le
    nlinarith [mul_pos hcp hb, mul_pos hcd' hpk]

end DictoNesting
