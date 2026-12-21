module

public import DictoNesting.VolZ

@[expose] public section

/-!
# Kinds of pieces: congruence with a kept corner, decided by Gram matrices (roadmap L4.1–L4.3)

A piece with a kept corner at the origin is given by its three edge vectors `u₀, u₁, u₂` from that corner (a cone
tetrahedron; a DICTO heptahedron is fixed by its tetrahedron, #126). Two pieces are of the same kind (`SameKind`) when a
linear isometry of space, mirror images allowed, carries the three vectors of one onto those of the other in some order
(every isometry fixing the corner is linear).

* `sameKind_gram`: same kind ⇒ the Gram matrices agree up to a simultaneous permutation;
* `sameKind_of_gram`: conversely, for independent vectors, equal Gram matrices up to a permutation give the isometry (a basis
  map preserving inner products; Mathlib `isometryOfInner`);
* `card_kinds`: with representatives that are pairwise of different kinds and cover every piece, the number of kinds (the
  classes of `SameKind`) is the number of representatives;
* `card_kinds_z`: the same on exact `ℤ[φ]` data, every condition decided by the kernel (`zgram`: Gram matrices equal up to a
  permutation; `ev` is injective because `√5` is irrational).

With Claude (Anthropic). DICTO's roadmap, 11 Dec 2026.
-/

namespace DictoNesting

open DehnCanon.Library DictoHeptahedraProof
open scoped RealInnerProductSpace

/-- Same kind: a linear isometry (mirror images allowed) carries the three edge vectors onto the other three in some order. -/
def SameKind (u v : Fin 3 → R3) : Prop :=
  ∃ (g : R3 ≃ₗᵢ[ℝ] R3) (σ : Equiv.Perm (Fin 3)), ∀ i, g (u i) = v (σ i)

lemma sameKind_refl (u : Fin 3 → R3) : SameKind u u := ⟨LinearIsometryEquiv.refl ℝ R3, 1, fun _ => rfl⟩

lemma sameKind_symm {u v : Fin 3 → R3} (h : SameKind u v) : SameKind v u := by
  obtain ⟨g, σ, h⟩ := h
  refine ⟨g.symm, σ⁻¹, fun i => ?_⟩
  have := h (σ⁻¹ i)
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
  rw [← this, LinearIsometryEquiv.symm_apply_apply, Equiv.Perm.inv_def]

lemma sameKind_trans {u v w : Fin 3 → R3} (h1 : SameKind u v) (h2 : SameKind v w) : SameKind u w := by
  obtain ⟨g, σ, h⟩ := h1; obtain ⟨g', σ', h'⟩ := h2
  exact ⟨g.trans g', σ' * σ, fun i => by rw [LinearIsometryEquiv.trans_apply, h, h']; rfl⟩

/-- **Same kind ⇒ equal Gram matrices up to a permutation.** -/
theorem sameKind_gram {u v : Fin 3 → R3} (h : SameKind u v) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i j, ⟪u i, u j⟫ = ⟪v (σ i), v (σ j)⟫ := by
  obtain ⟨g, σ, h⟩ := h
  exact ⟨σ, fun i j => by rw [← h i, ← h j, LinearIsometryEquiv.inner_map_map]⟩

/-- **Equal Gram matrices up to a permutation ⇒ same kind** (independent vectors). -/
theorem sameKind_of_gram {u v : Fin 3 → R3} (hu : LinearIndependent ℝ u) (σ : Equiv.Perm (Fin 3))
    (hg : ∀ i j, ⟪u i, u j⟫ = ⟪v (σ i), v (σ j)⟫) : SameKind u v := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ R3 := by simp
  let b : Module.Basis (Fin 3) ℝ R3 := basisOfLinearIndependentOfCardEqFinrank hu hcard
  have hb : ∀ i, b i = u i := fun i => by simp [b]
  let f : R3 →ₗ[ℝ] R3 := b.constr ℝ (fun i => v (σ i))
  have hf : ∀ i, f (b i) = v (σ i) := fun i => by simp [f]
  have key : ∀ i y, ⟪f (b i), f y⟫ = ⟪b i, y⟫ := by
    intro i y
    rw [← b.sum_repr y, map_sum, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, inner_smul_right, inner_smul_right, hf, hf, hb, hb, hg]
  have hinner : ∀ x y, ⟪f x, f y⟫ = ⟪x, y⟫ := by
    intro x y
    rw [← b.sum_repr x, map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_left, key]
  let F : R3 →ₗᵢ[ℝ] R3 := f.isometryOfInner hinner
  refine ⟨F.toLinearIsometryEquiv rfl, σ, fun i => ?_⟩
  show f (u i) = v (σ i)
  rw [← hb, hf]

/-- The kinds of a finite family of pieces: the classes of `SameKind`. -/
def kindSetoid {n : ℕ} (pc : Fin n → Fin 3 → R3) : Setoid (Fin n) where
  r k l := SameKind (pc k) (pc l)
  iseqv := ⟨fun _ => sameKind_refl _, sameKind_symm, sameKind_trans⟩

/-- **Exact count of kinds** from representatives that cover every piece and are pairwise of different kinds. -/
theorem card_kinds {n N : ℕ} (pc : Fin n → Fin 3 → R3) (reps : Fin N → Fin n)
    (hcov : ∀ k, ∃ r, SameKind (pc k) (pc (reps r)))
    (hdist : ∀ r r', SameKind (pc (reps r)) (pc (reps r')) → r = r') :
    Nat.card (Quotient (kindSetoid pc)) = N := by
  let φ : Fin N → Quotient (kindSetoid pc) := fun r => Quotient.mk _ (reps r)
  have hbij : Function.Bijective φ := by
    refine ⟨fun r r' h => hdist r r' (Quotient.exact h), fun q => ?_⟩
    induction q using Quotient.inductionOn with
    | h k =>
      obtain ⟨r, hr⟩ := hcov k
      exact ⟨r, Quotient.sound (sameKind_symm hr)⟩
  rw [← Nat.card_eq_of_bijective φ hbij, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Exact data -/

lemma ev_injective : Function.Injective ev := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [ev] at h
  by_cases hbd : b = d
  · subst hbd; simp only [Prod.mk.injEq, and_true]; exact_mod_cast (by linarith : (a : ℝ) = c)
  · exfalso
    have hne : ((b : ℝ) - d) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hbd
    have hg : gold = (c - a) / (b - d) := by field_simp; linarith
    apply irrational_sqrt5
    refine ⟨2 * ((c - a) / (b - d) : ℚ) - 1, ?_⟩
    push_cast; rw [← hg]; simp [gold]; ring

/-- The real edge vectors of a piece given by exact data. -/
noncomputable def zpiece (a : Fin 3 → ZV) : Fin 3 → R3 := fun i => toR3 (evV (a i))

lemma inner_zpiece (a b : Fin 3 → ZV) (i j : Fin 3) : ⟪zpiece a i, zpiece b j⟫ = ev (zvDot (a i) (b j)) := by
  rw [zpiece, zpiece, inner_toR3_evV, fLin_evV]

/-- Gram matrices equal up to a permutation, on exact data (decidable). -/
def zgram (a b : Fin 3 → ZV) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), ∀ i j, zvDot (a i) (a j) = zvDot (b (σ i)) (b (σ j))

instance (a b : Fin 3 → ZV) : Decidable (zgram a b) := by unfold zgram; infer_instance

/-- A nonzero determinant test on exact data. -/
def zdetNZ (a : Fin 3 → ZV) : Bool := zpPos (zvDet (a 0) (a 1) (a 2)) || zpPos (zpNeg (zvDet (a 0) (a 1) (a 2)))

lemma linIndep_zpiece {a : Fin 3 → ZV} (h : zdetNZ a = true) : LinearIndependent ℝ (zpiece a) := by
  have hd : trip (evV (a 0)) (evV (a 1)) (evV (a 2)) ≠ 0 := by
    rw [trip_evV]
    simp only [zdetNZ, Bool.or_eq_true] at h
    rcases h with h | h
    · exact (ev_pos h).ne'
    · have := ev_pos h; rw [ev_zpNeg] at this; linarith
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => evV (a i)
  have hA : A.det ≠ 0 := by
    have e : A.det = trip (evV (a 0)) (evV (a 1)) (evV (a 2)) := by
      rw [Matrix.det_fin_three]; simp [A, trip]; ring
    rw [e]; exact hd
  have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hA
  have : zpiece a = (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm ∘ fun i => A i := by
    funext i; rfl
  rw [this]
  exact hrows.map' _ (LinearEquiv.ker _)

lemma sameKind_zpiece_iff {a b : Fin 3 → ZV} (ha : zdetNZ a = true) : SameKind (zpiece a) (zpiece b) ↔ zgram a b := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := sameKind_gram h
    exact ⟨σ, fun i j => ev_injective (by rw [← inner_zpiece, ← inner_zpiece, hσ])⟩
  · rintro ⟨σ, hσ⟩
    exact sameKind_of_gram (linIndep_zpiece ha) σ fun i j => by rw [inner_zpiece, inner_zpiece, hσ]

/-- **Exact count of kinds on exact data**: every condition is decided by the kernel. -/
theorem card_kinds_z {n N : ℕ} (pz : Fin n → Fin 3 → ZV) (reps : Fin N → Fin n)
    (hind : ∀ k, zdetNZ (pz k) = true) (hcov : ∀ k, ∃ r, zgram (pz k) (pz (reps r)))
    (hdist : ∀ r r', zgram (pz (reps r)) (pz (reps r')) → r = r') :
    Nat.card (Quotient (kindSetoid fun k => zpiece (pz k))) = N :=
  card_kinds _ reps (fun k => by obtain ⟨r, hr⟩ := hcov k; exact ⟨r, (sameKind_zpiece_iff (hind k)).2 hr⟩)
    (fun r r' h => hdist r r' ((sameKind_zpiece_iff (hind _)).1 h))

end DictoNesting
