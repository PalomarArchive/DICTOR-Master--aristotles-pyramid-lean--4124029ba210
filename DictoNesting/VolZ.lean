module

public import DictoNesting.VolFan
public import DictoNesting.DehnBridge

@[expose] public section

/-!
# Volumes of `ℤ[φ]` solids from kernel-checked fan certificates (roadmap L3.3)

A solid `sol (nR A) (bR B)` with exact `ℤ[φ]` face data `A, B`, corners `P` and, for each face, the list of its corners in
cyclic order, has volume `Σ det / 6` over its fan tetrahedra (`volume_sol_zfan`), once the conditions of `FanCert` are
checked by the kernel on the exact data (`ZFan`): every number is an element of `ℤ[φ]`, every sign a `zpPos` test. The sum
is then one element `T` of `ℤ[φ]` (`volume_sol_eq`): volume `= T / 6`.

With Claude (Anthropic). DICTO's roadmap, 11 Dec 2026.
-/

namespace DictoNesting

open MeasureTheory Set DehnCanon.Library DictoHeptahedraProof
open scoped RealInnerProductSpace

lemma dot3_evV (u w : ZV) : dot3 (evV u) (evV w) = ev (zvDot u w) := by
  rw [← fLin_evV]; simp [dot3, fLin, evV]

lemma cross3_evV (u w : ZV) : cross3 (evV u) (evV w) = evV (zvCross u w) := by
  funext i; fin_cases i <;> simp [cross3, evV, zvCross, ev_sub, ev_mul]

lemma trip_evV (u w z : ZV) : trip (evV u) (evV w) (evV z) = ev (zvDet u w z) := by
  rw [trip_eq_dot', cross3_evV, dot3_evV, zvDet]

lemma ev_zpNeg (x : ZP) : ev (zpNeg x) = -ev x := by simp [ev, zpNeg]; ring

lemma ev_add' (x y : ZP) : ev (x + y) = ev x + ev y := by simp [ev]; ring

/-- `ev` as an additive map. -/
noncomputable def evHom : ZP →+ ℝ where
  toFun := ev
  map_zero' := by simp [ev]
  map_add' := ev_add'

/-- A nonzero test for a `ℤ[φ]` vector: some coordinate has a sign. -/
def zvNZ (w : ZV) : Bool :=
  zpPos w.1 || zpPos (zpNeg w.1) || zpPos w.2.1 || zpPos (zpNeg w.2.1) || zpPos w.2.2 || zpPos (zpNeg w.2.2)

lemma evV_ne_zero {w : ZV} (h : zvNZ w = true) : evV w ≠ 0 := by
  intro h0
  have e0 := congrFun h0 0; have e1 := congrFun h0 1; have e2 := congrFun h0 2
  simp only [evV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] at e0 e1 e2
  simp only [zvNZ, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · have := ev_pos h; linarith
  · have := ev_pos h; rw [ev_zpNeg] at this; linarith
  · have := ev_pos h; linarith
  · have := ev_pos h; rw [ev_zpNeg] at this; linarith
  · have := ev_pos h; linarith
  · have := ev_pos h; rw [ev_zpNeg] at this; linarith

/-- The corner of face `j` at fan position `k` (cyclic). -/
def zfc {nF nP : ℕ} (P : Fin nP → ZV) (L : Fin nF → List (Fin nP)) (j : Fin nF) (k : ℕ) : ZV :=
  match (L j)[k % (L j).length]? with
  | some i => P i
  | none => ((0, 0), (0, 0), (0, 0))

/-- The kernel-checkable fan certificate on exact data. -/
structure ZFan {nF nP : ℕ} (A : Fin nF → ZV) (B : Fin nF → ZP) (P : Fin nP → ZV) (L : Fin nF → List (Fin nP))
    (g : Fin nF → ℕ → Fin nF) (μn : Fin nF → ℕ → ZP) (μd : ℕ) : Prop where
  nF_pos : 0 < nF
  μd_pos : 0 < μd
  b_pos : ∀ j, zpPos (B j) = true
  m_ge : ∀ j, 3 ≤ (L j).length
  on_face : ∀ j, ∀ k < (L j).length, zvDot (A j) (zfc P L j k) = B j
  in_poly : ∀ j, ∀ k < (L j).length, ∀ i, zpNonneg (zpSub (B i) (zvDot (A i) (zfc P L j k))) = true
  edge : ∀ j, ∀ k < (L j).length, zpPos (μn j k) = true ∧
    zvSmul ((μd : ℤ), 0) (zvCross (zfc P L j k) (zfc P L j (k + 1))) =
      zvSmul (μn j k) (zvSub (zvSmul (B (g j k)) (A j)) (zvSmul (B j) (A (g j k))))
  tri_pos : ∀ j, ∀ k < (L j).length, 1 ≤ k → k + 1 < (L j).length →
    zpPos (zvDet (zfc P L j 0) (zfc P L j k) (zfc P L j (k + 1))) = true
  order : ∀ j, ∀ l < (L j).length, ∀ i < l, 1 ≤ i →
    zpNonneg (zvDet (zfc P L j 0) (zfc P L j i) (zfc P L j l)) = true
  distinct : ∀ j j', j ≠ j' → zvNZ (zvSub (zvSmul (B j') (A j)) (zvSmul (B j) (A j'))) = true

lemma fanCert_of_zfan {nF nP : ℕ} {A : Fin nF → ZV} {B : Fin nF → ZP} {P : Fin nP → ZV} {L : Fin nF → List (Fin nP)}
    {g : Fin nF → ℕ → Fin nF} {μn : Fin nF → ℕ → ZP} {μd : ℕ} (h : ZFan A B P L g μn μd) :
    FanCert (fun j => evV (A j)) (fun j => ev (B j)) (fun j => (L j).length) (fun j k => evV (zfc P L j k)) where
  nF_pos := h.nF_pos
  b_pos j := ev_pos (h.b_pos j)
  m_ge := h.m_ge
  cyc j := by simp [zfc]
  on_face j k hk := by rw [dot3_evV, h.on_face j k hk]
  in_poly j k hk i := by
    have := ev_nonneg (h.in_poly j k hk i); rw [ev_sub, ← dot3_evV] at this; linarith
  edge j k hk := by
    obtain ⟨hμ, he⟩ := h.edge j k hk
    refine ⟨g j k, ev (μn j k) / μd, div_pos (ev_pos hμ) (by exact_mod_cast h.μd_pos), ?_⟩
    have e := congrArg evV he
    rw [evV_smul, evV_smul, evV_sub, evV_smul, evV_smul, ← cross3_evV] at e
    have hd : ev ((μd : ℤ), 0) = (μd : ℝ) := by simp [ev]
    rw [hd] at e
    have hμd : (μd : ℝ) ≠ 0 := by exact_mod_cast h.μd_pos.ne'
    funext i
    have := congrFun e i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
    field_simp
    linarith
  tri_pos j k hk1 hk2 := by rw [trip_evV]; exact ev_pos (h.tri_pos j k (by omega) hk1 hk2)
  order j i l hi hil hl := by rw [trip_evV]; exact ev_nonneg (h.order j l hl i hil hi)
  distinct j j' hne := by
    have := evV_ne_zero (h.distinct j j' hne)
    rwa [evV_sub, evV_smul, evV_smul] at this

/-- The station set is the preimage of the coordinate solid. -/
lemma sol_eq_preimage {nF : ℕ} (A : Fin nF → ZV) (B : Fin nF → ZP) :
    sol (nR A) (bR B) = WithLp.ofLp ⁻¹' polyP (fun j => evV (A j)) (fun j => ev (B j)) := by
  ext x
  simp only [sol, polyP, Set.mem_preimage, Set.mem_ofPred_eq, nR, bR]
  have hx : x = toR3 (WithLp.ofLp x) := by simp [toR3]
  refine forall_congr' fun j => ?_
  rw [hx, inner_toR3]; simp [dot3, toR3]

lemma polyP_closed {nF : ℕ} (a : Fin nF → Fin 3 → ℝ) (b : Fin nF → ℝ) : IsClosed (polyP a b) := by
  simp only [polyP, Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le (by unfold dot3; fun_prop) continuous_const

/-- **The volume of a `ℤ[φ]` solid from its fan certificate.** -/
theorem volume_sol_eq {nF nP : ℕ} {A : Fin nF → ZV} {B : Fin nF → ZP} {P : Fin nP → ZV} {L : Fin nF → List (Fin nP)}
    {g : Fin nF → ℕ → Fin nF} {μn : Fin nF → ℕ → ZP} {μd : ℕ} (h : ZFan A B P L g μn μd) (T : ZP)
    (hT : ∑ j, ∑ k ∈ Finset.Ico 1 ((L j).length - 1), zvDet (zfc P L j 0) (zfc P L j k) (zfc P L j (k + 1)) = T) :
    volume (sol (nR A) (bR B)) = ENNReal.ofReal (ev T / 6) := by
  have hc := fanCert_of_zfan h
  rw [sol_eq_preimage, (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
    (polyP_closed _ _).measurableSet.nullMeasurableSet, volume_polyP hc]
  have hpos : ∀ j, ∀ k ∈ Finset.Ico 1 ((L j).length - 1),
      0 ≤ trip (evV (zfc P L j 0)) (evV (zfc P L j k)) (evV (zfc P L j (k + 1))) / 6 := by
    intro j k hk; rw [Finset.mem_Ico] at hk
    exact div_nonneg (hc.tri_pos j k hk.1 (by omega)).le (by norm_num)
  rw [Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_sum_of_nonneg (hpos j)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg (hpos j)]
  congr 1
  have : ev T = evHom T := rfl
  rw [this, ← hT, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trip_evV]; rfl

/-- **Inclusion of `ℤ[φ]` solids from corners** (kernel-checked: every corner of the first satisfies every plane of the
second). -/
theorem sol_subset_of_zfan {nF nP nF' : ℕ} {A : Fin nF → ZV} {B : Fin nF → ZP} {P : Fin nP → ZV}
    {L : Fin nF → List (Fin nP)} {g : Fin nF → ℕ → Fin nF} {μn : Fin nF → ℕ → ZP} {μd : ℕ} (h : ZFan A B P L g μn μd)
    {A' : Fin nF' → ZV} {B' : Fin nF' → ZP} (hb' : ∀ i, zpPos (B' i) = true)
    (hv : ∀ j, ∀ k < (L j).length, ∀ i, zpNonneg (zpSub (B' i) (zvDot (A' i) (zfc P L j k))) = true) :
    sol (nR A) (bR B) ⊆ sol (nR A') (bR B') := by
  rw [sol_eq_preimage, sol_eq_preimage]
  refine Set.preimage_mono (polyP_subset_of_corners (fanCert_of_zfan h) (fun i => ev_pos (hb' i)) ?_)
  intro j k hk i
  have := ev_nonneg (hv j k hk i); rw [ev_sub, ← dot3_evV] at this; linarith

end DictoNesting
