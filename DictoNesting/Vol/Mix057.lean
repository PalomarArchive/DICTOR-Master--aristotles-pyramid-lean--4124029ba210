module

public import DictoNesting.VolZ

@[expose] public section

/-!
# Paper 057, "Every Mix of the Platonic Solids Fills Space": the kit of Table 1, exact

Every piece is given by exact corners in `ℤ[φ]³` (a frame at twice the true size, or `2√2`, `8√2` times for `P`, `Q`), as
the convex hull of its corners: a translate `t + sol(A, B)` of a solid round the origin whose kernel-checked fan
certificate (`VolZ.ZFan`) proves it is the union of its fan tetrahedra and gives its volume `T / 6`.

* Table 1 volumes: roof `(1 + 3φ/2)/6`, `X = φ³ − roof`, `Y = φ³ + roof`, `S = φ/2`, `A = φ/12`, `P = √2/6`, `Q = √2/48`,
  `Q′ = φ⁶/96`; also the cube `φ³`, the dodecahedron `2 + 7φ/2`, the icosahedron `5φ²/6`, the octahedron of edge `L`
  `φ⁶/6`.
* `X`, `S` (cube minus roofs pointing in) by measure differences: the roofs lie in the cube and meet pairwise in a plane
  (exact separating planes).
* `A` = two tetrahedra round one corner of the octahedron of edge `L`; the icosahedron and the twelve tetrahedra of the six
  caps lie in the octahedron, meet pairwise in planes, and fill it up to a null set (`octa_decomp`).
* Table 1 caption: `A`, `S`, `X` are not convex (explicit pairs of points whose midpoint is outside).

With Claude (Anthropic). Study 2026-10-22-platonic-mix-step1 (paper 057).
-/

namespace DictoNesting.Mix057

open MeasureTheory Set DehnCanon.Library DictoHeptahedraProof DictoNesting
open scoped RealInnerProductSpace Pointwise

set_option maxRecDepth 200000

/-- A solid round the origin translated by `t`. -/
noncomputable def piece {n : ℕ} (t : ZV) (A : Fin n → ZV) (B : Fin n → ZP) : Set R3 :=
  toR3 (evV t) +ᵥ sol (nR A) (bR B)

lemma volume_piece {n : ℕ} (t : ZV) (A : Fin n → ZV) (B : Fin n → ZP) :
    volume (piece t A B) = volume (sol (nR A) (bR B)) := measure_vadd _ _ _

lemma sol_closed' {n : ℕ} (a : Fin n → R3) (b : Fin n → ℝ) : IsClosed (sol a b) := by
  have : sol a b = ⋂ i, {x : R3 | ⟪a i, x⟫ ≤ b i} := by ext x; simp [sol]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const

lemma piece_meas {n : ℕ} (t : ZV) (A : Fin n → ZV) (B : Fin n → ZP) : MeasurableSet (piece t A B) :=
  (sol_closed' _ _).measurableSet.const_vadd _

lemma inner_evV (a w : ZV) : ⟪toR3 (evV a), toR3 (evV w)⟫ = ev (zvDot a w) := by
  rw [inner_toR3_evV, fLin_evV]

lemma mem_piece_iff {n : ℕ} {t : ZV} {A : Fin n → ZV} {B : Fin n → ZP} {x : R3} :
    x ∈ piece t A B ↔ x - toR3 (evV t) ∈ sol (nR A) (bR B) := by
  rw [piece, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

lemma toR3_evV_sub (u w : ZV) : toR3 (evV u) - toR3 (evV w) = toR3 (evV (zvSub u w)) := by
  rw [evV_sub, map_sub]

/-- A point in a piece, checked exactly. -/
lemma mem_piece_of {n : ℕ} {t : ZV} {A : Fin n → ZV} {B : Fin n → ZP} (w : ZV)
    (h : ∀ i, zpNonneg (zpSub (B i) (zvDot (A i) (zvSub w t))) = true) : toR3 (evV w) ∈ piece t A B := by
  rw [mem_piece_iff, toR3_evV_sub]
  intro i
  have := ev_nonneg (h i)
  rw [ev_sub] at this
  simp only [nR, bR]; rw [inner_evV]; linarith

/-- A point outside a piece: it violates some face, checked exactly. -/
lemma not_mem_piece_of {n : ℕ} {t : ZV} {A : Fin n → ZV} {B : Fin n → ZP} (w : ZV)
    (h : ∃ j, zpPos (zpSub (zvDot (A j) (zvSub w t)) (B j)) = true) : toR3 (evV w) ∉ piece t A B := by
  obtain ⟨j, h⟩ := h
  rw [mem_piece_iff, toR3_evV_sub]
  intro hx
  have h1 := hx j
  have := ev_pos h
  rw [ev_sub] at this
  simp only [nR, bR] at h1; rw [inner_evV] at h1; linarith

lemma sol_convex {n : ℕ} (a : Fin n → R3) (b : Fin n → ℝ) : Convex ℝ (sol a b) := by
  intro x hx y hy u v hu hv huv i
  have h1 := hx i; have h2 := hy i
  simp only [inner_add_right, inner_smul_right]
  have e : b i = u * b i + v * b i := by rw [← add_mul, huv, one_mul]
  linarith [mul_le_mul_of_nonneg_left h1 hu, mul_le_mul_of_nonneg_left h2 hv]

lemma piece_convex {n : ℕ} (t : ZV) (A : Fin n → ZV) (B : Fin n → ZP) : Convex ℝ (piece t A B) :=
  (sol_convex _ _).vadd _

lemma vol_smul {s : Set R3} {v r : ℝ} (hr : 0 < r) (h : volume s = ENNReal.ofReal v) :
    volume (r • s) = ENNReal.ofReal (r ^ 3 * v) := by
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, h, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (pow_pos hr 3)]

/-- A midpoint test against convexity: two points of `r • s` whose midpoint is not in it. -/
lemma not_convex_of {s : Set R3} {r : ℝ} (hr : r ≠ 0) {p q m : R3} (hp : p ∈ s) (hq : q ∈ s) (hm : m ∉ s)
    (hpq : p + q = (2 : ℝ) • m) : ¬ Convex ℝ (r • s) := by
  intro hc
  have h := hc (Set.smul_mem_smul_set hp) (Set.smul_mem_smul_set hq) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • r • p + (1 / 2 : ℝ) • r • q = r • m := by
    rw [smul_comm _ r p, smul_comm _ r q, ← smul_add, ← smul_add, hpq, smul_smul, smul_smul]; congr 1; ring
  rw [e, Set.smul_mem_smul_set_iff₀ hr] at h
  exact hm h

lemma evV_mid (p q m : ZV) (h : zvAdd p q = zvSmul (2, 0) m) :
    toR3 (evV p) + toR3 (evV q) = (2 : ℝ) • toR3 (evV m) := by
  rw [← map_add, ← evV_add, h, evV_smul]
  have : ev (2, 0) = 2 := by simp [ev]
  rw [this, map_smul]

/-- **Inclusion of pieces from corners** (kernel-checked: every corner of the first satisfies every shifted plane of the
second). -/
theorem piece_subset {nF nP nF' : ℕ} {A : Fin nF → ZV} {B : Fin nF → ZP} {P : Fin nP → ZV}
    {L : Fin nF → List (Fin nP)} {g : Fin nF → ℕ → Fin nF} {μn : Fin nF → ℕ → ZP} {μd : ℕ} (h : ZFan A B P L g μn μd)
    (t : ZV) {A' : Fin nF' → ZV} {B' : Fin nF' → ZP} (t' : ZV)
    (hb : ∀ i, zpPos (zpSub (B' i) (zvDot (A' i) (zvSub t t'))) = true)
    (hv : ∀ j, ∀ k < (L j).length, ∀ i,
      zpNonneg (zpSub (zpSub (B' i) (zvDot (A' i) (zvSub t t'))) (zvDot (A' i) (zfc P L j k))) = true) :
    piece t A B ⊆ piece t' A' B' := by
  have hs := sol_subset_of_zfan h (A' := A') (B' := fun i => zpSub (B' i) (zvDot (A' i) (zvSub t t'))) hb hv
  intro x hx
  rw [mem_piece_iff] at hx ⊢
  have hy := hs hx
  intro i
  have h1 := hy i
  simp only [nR, bR, ev_sub] at h1 ⊢
  rw [← inner_evV, ← toR3_evV_sub] at h1
  have e : x - toR3 (evV t') = (x - toR3 (evV t)) + (toR3 (evV t) - toR3 (evV t')) := by abel
  rw [e, inner_add_right]
  linarith

lemma evV_neg (u : ZV) : evV (zvNeg u) = -evV u := by
  funext i; fin_cases i <;> simp [evV, zvNeg]

/-- An affine plane of 3-space is null. -/
lemma hyperplane_null (N : R3) (hN : N ≠ 0) (c : ℝ) : volume {x : R3 | ⟪N, x⟫ = c} = 0 := by
  have hNN : ⟪N, N⟫ ≠ 0 := by simpa using hN
  set p : R3 := (c / ⟪N, N⟫) • N
  set K : Submodule ℝ R3 := LinearMap.ker (innerₛₗ ℝ N)
  have e : {x : R3 | ⟪N, x⟫ = c} = p +ᵥ (K : Set R3) := by
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe, LinearMap.mem_ker]
    change ⟪N, x⟫ = c ↔ ⟪N, -p + x⟫ = 0
    rw [inner_add_right, inner_neg_right]
    simp only [p, inner_smul_right]
    rw [div_mul_cancel₀ _ hNN]
    constructor <;> intro h <;> linarith
  have hK : K ≠ ⊤ := by
    intro h
    have : N ∈ K := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at this
    change ⟪N, N⟫ = 0 at this
    exact hNN this
  rw [e, measure_vadd]
  exact Measure.addHaar_submodule volume K hK

/-- **Two pieces separated by the plane `n · x = c` meet in a null set** (kernel-checked: the corners of the first satisfy
`n · x ≤ c`, those of the second `n · x ≥ c`). -/
theorem piece_inter_null {nF1 nP1 nF2 nP2 : ℕ} {A1 : Fin nF1 → ZV} {B1 : Fin nF1 → ZP} {P1 : Fin nP1 → ZV}
    {L1 : Fin nF1 → List (Fin nP1)} {g1 : Fin nF1 → ℕ → Fin nF1} {μ1 : Fin nF1 → ℕ → ZP} {d1 : ℕ}
    {A2 : Fin nF2 → ZV} {B2 : Fin nF2 → ZP} {P2 : Fin nP2 → ZV}
    {L2 : Fin nF2 → List (Fin nP2)} {g2 : Fin nF2 → ℕ → Fin nF2} {μ2 : Fin nF2 → ℕ → ZP} {d2 : ℕ}
    (h1 : ZFan A1 B1 P1 L1 g1 μ1 d1) (h2 : ZFan A2 B2 P2 L2 g2 μ2 d2) (t1 t2 : ZV) (n : ZV) (c : ZP)
    (hn : zvNZ n = true)
    (hb1 : ∀ i, zpPos (zpSub (![c] i) (zvDot (![n] i) (zvSub t1 ((0, 0), (0, 0), (0, 0))))) = true)
    (hv1 : ∀ j, ∀ k < (L1 j).length, ∀ i,
      zpNonneg (zpSub (zpSub (![c] i) (zvDot (![n] i) (zvSub t1 ((0, 0), (0, 0), (0, 0)))))
        (zvDot (![n] i) (zfc P1 L1 j k))) = true)
    (hb2 : ∀ i, zpPos (zpSub (![zpNeg c] i) (zvDot (![zvNeg n] i) (zvSub t2 ((0, 0), (0, 0), (0, 0))))) = true)
    (hv2 : ∀ j, ∀ k < (L2 j).length, ∀ i,
      zpNonneg (zpSub (zpSub (![zpNeg c] i) (zvDot (![zvNeg n] i) (zvSub t2 ((0, 0), (0, 0), (0, 0)))))
        (zvDot (![zvNeg n] i) (zfc P2 L2 j k))) = true) :
    volume (piece t1 A1 B1 ∩ piece t2 A2 B2) = 0 := by
  have s1 := piece_subset h1 t1 (A' := ![n]) (B' := ![c]) ((0, 0), (0, 0), (0, 0)) hb1 hv1
  have s2 := piece_subset h2 t2 (A' := ![zvNeg n]) (B' := ![zpNeg c]) ((0, 0), (0, 0), (0, 0)) hb2 hv2
  have hN : toR3 (evV n) ≠ 0 := by
    intro h0; apply evV_ne_zero hn
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.injective (by simpa [toR3] using h0)
  refine measure_mono_null (fun x hx => ?_) (hyperplane_null _ hN (ev c))
  obtain ⟨hx1, hx2⟩ := hx
  have a1 := mem_piece_iff.1 (s1 hx1) 0
  have a2 := mem_piece_iff.1 (s2 hx2) 0
  have z : toR3 (evV ((0, 0), (0, 0), (0, 0))) = 0 := by
    have : evV ((0, 0), (0, 0), (0, 0)) = 0 := by funext i; fin_cases i <;> simp [evV, ev]
    rw [this, map_zero]
  simp only [nR, bR, z, sub_zero, Matrix.cons_val_zero, evV_neg, map_neg, inner_neg_left, ev_neg] at a1 a2
  show ⟪toR3 (evV n), x⟫ = ev c
  linarith


namespace PCube
def sA : Fin 6 → ZV := ![((1, 1), (0, 0), (0, 0)), ((0, 0), (1, 1), (0, 0)), ((0, 0), (0, 0), (1, 1)), ((0, 0), (0, 0), (-1, -1)), ((0, 0), (-1, -1), (0, 0)), ((-1, -1), (0, 0), (0, 0))]
def sB : Fin 6 → ZP := ![(1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2)]
def sP : Fin 8 → ZV := ![((0, 1), (0, 1), (0, 1)), ((0, 1), (0, 1), (0, -1)), ((0, 1), (0, -1), (0, 1)), ((0, 1), (0, -1), (0, -1)), ((0, -1), (0, 1), (0, 1)), ((0, -1), (0, 1), (0, -1)), ((0, -1), (0, -1), (0, 1)), ((0, -1), (0, -1), (0, -1))]
def tr : ZV := ((0, 0), (0, 0), (0, 0))
def fL : Fin 6 → List (Fin 8) := ![[0, 2, 3, 1], [0, 1, 5, 4], [0, 4, 6, 2], [1, 3, 7, 5], [2, 6, 7, 3], [4, 5, 7, 6]]
def fGL : Fin 6 → List (Fin 6) := ![[2, 4, 3, 1], [0, 3, 5, 2], [1, 5, 4, 0], [0, 4, 5, 1], [2, 5, 3, 0], [1, 3, 4, 2]]
def fML : Fin 6 → List ZP := ![[(-6, 4), (-6, 4), (-6, 4), (-6, 4)], [(-6, 4), (-6, 4), (-6, 4), (-6, 4)], [(-6, 4), (-6, 4), (-6, 4), (-6, 4)], [(-6, 4), (-6, 4), (-6, 4), (-6, 4)], [(-6, 4), (-6, 4), (-6, 4), (-6, 4)], [(-6, 4), (-6, 4), (-6, 4), (-6, 4)]]
def fG (j : Fin 6) (k : ℕ) : Fin 6 := (fGL j).getD k 0
def fM (j : Fin 6) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 1 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (48, 96) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (48, 96) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PCube

namespace PRoofxp
def sA : Fin 5 → ZV := ![((1, 1), (0, 0), (0, 0)), ((-1, -1), (0, 1), (0, 0)), ((-1, 0), (0, 0), (0, 1)), ((-1, 0), (0, 0), (0, -1)), ((-1, -1), (0, -1), (0, 0))]
def sB : Fin 5 → ZP := ![(0, 1), (1, 0), (2, 0), (2, 0), (1, 0)]
def sP : Fin 6 → ZV := ![((-1, 1), (0, 1), (0, 1)), ((-1, 1), (0, 1), (0, -1)), ((-1, 1), (0, -1), (0, 1)), ((-1, 1), (0, -1), (0, -1)), ((-2, 1), (0, 0), (1, 0)), ((-2, 1), (0, 0), (-1, 0))]
def tr : ZV := ((1, 0), (0, 0), (0, 0))
def fL : Fin 5 → List (Fin 6) := ![[0, 2, 3, 1], [0, 1, 5, 4], [0, 4, 2], [1, 3, 5], [2, 4, 5, 3]]
def fGL : Fin 5 → List (Fin 5) := ![[2, 4, 3, 1], [0, 3, 4, 2], [1, 4, 0], [0, 4, 1], [2, 1, 3, 0]]
def fML : Fin 5 → List ZP := ![[(4, -2), (4, -2), (4, -2), (4, -2)], [(4, -2), (2, -1), (-3, 2), (2, -1)], [(2, -1), (2, -1), (4, -2)], [(4, -2), (2, -1), (2, -1)], [(2, -1), (-3, 2), (2, -1), (4, -2)]]
def fG (j : Fin 5) (k : ℕ) : Fin 5 := (fGL j).getD k 0
def fM (j : Fin 5) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 1 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (8, 12) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (8, 12) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PRoofxp

namespace PRoofxm
def sA : Fin 5 → ZV := ![((-1, -1), (0, 0), (0, 0)), ((1, 1), (0, 1), (0, 0)), ((1, 0), (0, 0), (0, 1)), ((1, 0), (0, 0), (0, -1)), ((1, 1), (0, -1), (0, 0))]
def sB : Fin 5 → ZP := ![(0, 1), (1, 0), (2, 0), (2, 0), (1, 0)]
def sP : Fin 6 → ZV := ![((1, -1), (0, 1), (0, 1)), ((1, -1), (0, 1), (0, -1)), ((1, -1), (0, -1), (0, 1)), ((1, -1), (0, -1), (0, -1)), ((2, -1), (0, 0), (1, 0)), ((2, -1), (0, 0), (-1, 0))]
def tr : ZV := ((-1, 0), (0, 0), (0, 0))
def fL : Fin 5 → List (Fin 6) := ![[0, 1, 3, 2], [0, 4, 5, 1], [0, 2, 4], [1, 5, 3], [2, 3, 5, 4]]
def fGL : Fin 5 → List (Fin 5) := ![[1, 3, 4, 2], [2, 4, 3, 0], [0, 4, 1], [1, 4, 0], [0, 3, 1, 2]]
def fML : Fin 5 → List ZP := ![[(4, -2), (4, -2), (4, -2), (4, -2)], [(2, -1), (-3, 2), (2, -1), (4, -2)], [(4, -2), (2, -1), (2, -1)], [(2, -1), (2, -1), (4, -2)], [(4, -2), (2, -1), (-3, 2), (2, -1)]]
def fG (j : Fin 5) (k : ℕ) : Fin 5 := (fGL j).getD k 0
def fM (j : Fin 5) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 1 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (8, 12) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (8, 12) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PRoofxm

namespace PRoofyp
def sA : Fin 5 → ZV := ![((0, 0), (1, 1), (0, 0)), ((0, 1), (-1, 0), (0, 0)), ((0, 0), (-1, -1), (0, 1)), ((0, 0), (-1, -1), (0, -1)), ((0, -1), (-1, 0), (0, 0))]
def sB : Fin 5 → ZP := ![(0, 1), (2, 0), (1, 0), (1, 0), (2, 0)]
def sP : Fin 6 → ZV := ![((0, 1), (-1, 1), (0, 1)), ((0, 1), (-1, 1), (0, -1)), ((0, -1), (-1, 1), (0, 1)), ((0, -1), (-1, 1), (0, -1)), ((1, 0), (-2, 1), (0, 0)), ((-1, 0), (-2, 1), (0, 0))]
def tr : ZV := ((0, 0), (1, 0), (0, 0))
def fL : Fin 5 → List (Fin 6) := ![[0, 1, 3, 2], [0, 4, 1], [0, 2, 5, 4], [1, 4, 5, 3], [2, 3, 5]]
def fGL : Fin 5 → List (Fin 5) := ![[1, 3, 4, 2], [2, 3, 0], [0, 4, 3, 1], [1, 2, 4, 0], [0, 3, 2]]
def fML : Fin 5 → List ZP := ![[(4, -2), (4, -2), (4, -2), (4, -2)], [(2, -1), (2, -1), (4, -2)], [(4, -2), (2, -1), (-3, 2), (2, -1)], [(2, -1), (-3, 2), (2, -1), (4, -2)], [(4, -2), (2, -1), (2, -1)]]
def fG (j : Fin 5) (k : ℕ) : Fin 5 := (fGL j).getD k 0
def fM (j : Fin 5) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 1 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (8, 12) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (8, 12) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PRoofyp

namespace PRoofym
def sA : Fin 5 → ZV := ![((0, 0), (-1, -1), (0, 0)), ((0, 1), (1, 0), (0, 0)), ((0, 0), (1, 1), (0, 1)), ((0, 0), (1, 1), (0, -1)), ((0, -1), (1, 0), (0, 0))]
def sB : Fin 5 → ZP := ![(0, 1), (2, 0), (1, 0), (1, 0), (2, 0)]
def sP : Fin 6 → ZV := ![((0, 1), (1, -1), (0, 1)), ((0, 1), (1, -1), (0, -1)), ((0, -1), (1, -1), (0, 1)), ((0, -1), (1, -1), (0, -1)), ((1, 0), (2, -1), (0, 0)), ((-1, 0), (2, -1), (0, 0))]
def tr : ZV := ((0, 0), (-1, 0), (0, 0))
def fL : Fin 5 → List (Fin 6) := ![[0, 2, 3, 1], [0, 1, 4], [0, 4, 5, 2], [1, 3, 5, 4], [2, 5, 3]]
def fGL : Fin 5 → List (Fin 5) := ![[2, 4, 3, 1], [0, 3, 2], [1, 3, 4, 0], [0, 4, 2, 1], [2, 3, 0]]
def fML : Fin 5 → List ZP := ![[(4, -2), (4, -2), (4, -2), (4, -2)], [(4, -2), (2, -1), (2, -1)], [(2, -1), (-3, 2), (2, -1), (4, -2)], [(4, -2), (2, -1), (-3, 2), (2, -1)], [(2, -1), (2, -1), (4, -2)]]
def fG (j : Fin 5) (k : ℕ) : Fin 5 := (fGL j).getD k 0
def fM (j : Fin 5) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 1 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (8, 12) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (8, 12) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PRoofym

namespace PRoofzp
def sA : Fin 5 → ZV := ![((0, 0), (0, 0), (1, 1)), ((0, 1), (0, 0), (-1, -1)), ((0, 0), (0, 1), (-1, 0)), ((0, 0), (0, -1), (-1, 0)), ((0, -1), (0, 0), (-1, -1))]
def sB : Fin 5 → ZP := ![(0, 1), (1, 0), (2, 0), (2, 0), (1, 0)]
def sP : Fin 6 → ZV := ![((0, 1), (0, 1), (-1, 1)), ((0, 1), (0, -1), (-1, 1)), ((0, -1), (0, 1), (-1, 1)), ((0, -1), (0, -1), (-1, 1)), ((0, 0), (1, 0), (-2, 1)), ((0, 0), (-1, 0), (-2, 1))]
def tr : ZV := ((0, 0), (0, 0), (1, 0))
def fL : Fin 5 → List (Fin 6) := ![[0, 2, 3, 1], [0, 1, 5, 4], [0, 4, 2], [1, 3, 5], [2, 4, 5, 3]]
def fGL : Fin 5 → List (Fin 5) := ![[2, 4, 3, 1], [0, 3, 4, 2], [1, 4, 0], [0, 4, 1], [2, 1, 3, 0]]
def fML : Fin 5 → List ZP := ![[(4, -2), (4, -2), (4, -2), (4, -2)], [(4, -2), (2, -1), (-3, 2), (2, -1)], [(2, -1), (2, -1), (4, -2)], [(4, -2), (2, -1), (2, -1)], [(2, -1), (-3, 2), (2, -1), (4, -2)]]
def fG (j : Fin 5) (k : ℕ) : Fin 5 := (fGL j).getD k 0
def fM (j : Fin 5) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 1 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (8, 12) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (8, 12) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PRoofzp

namespace PRoofzm
def sA : Fin 5 → ZV := ![((0, 0), (0, 0), (-1, -1)), ((0, 1), (0, 0), (1, 1)), ((0, 0), (0, 1), (1, 0)), ((0, 0), (0, -1), (1, 0)), ((0, -1), (0, 0), (1, 1))]
def sB : Fin 5 → ZP := ![(0, 1), (1, 0), (2, 0), (2, 0), (1, 0)]
def sP : Fin 6 → ZV := ![((0, 1), (0, 1), (1, -1)), ((0, 1), (0, -1), (1, -1)), ((0, -1), (0, 1), (1, -1)), ((0, -1), (0, -1), (1, -1)), ((0, 0), (1, 0), (2, -1)), ((0, 0), (-1, 0), (2, -1))]
def tr : ZV := ((0, 0), (0, 0), (-1, 0))
def fL : Fin 5 → List (Fin 6) := ![[0, 1, 3, 2], [0, 4, 5, 1], [0, 2, 4], [1, 5, 3], [2, 3, 5, 4]]
def fGL : Fin 5 → List (Fin 5) := ![[1, 3, 4, 2], [2, 4, 3, 0], [0, 4, 1], [1, 4, 0], [0, 3, 1, 2]]
def fML : Fin 5 → List ZP := ![[(4, -2), (4, -2), (4, -2), (4, -2)], [(2, -1), (-3, 2), (2, -1), (4, -2)], [(4, -2), (2, -1), (2, -1)], [(2, -1), (2, -1), (4, -2)], [(4, -2), (2, -1), (-3, 2), (2, -1)]]
def fG (j : Fin 5) (k : ℕ) : Fin 5 := (fGL j).getD k 0
def fM (j : Fin 5) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 1 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (8, 12) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (8, 12) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PRoofzm

namespace PY
def sA : Fin 9 → ZV := ![((1, 1), (0, 0), (0, 0)), ((0, 0), (1, 1), (0, 0)), ((0, 1), (0, 0), (1, 1)), ((0, 0), (0, 1), (1, 0)), ((0, 0), (0, 0), (-1, -1)), ((0, 0), (-1, -1), (0, 0)), ((0, 0), (0, -1), (1, 0)), ((-1, -1), (0, 0), (0, 0)), ((0, -1), (0, 0), (1, 1))]
def sB : Fin 9 → ZP := ![(1, 2), (1, 2), (2, 3), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 3)]
def sP : Fin 10 → ZV := ![((0, 1), (0, 1), (0, 1)), ((0, 1), (0, 1), (0, -1)), ((0, 1), (0, -1), (0, 1)), ((0, 1), (0, -1), (0, -1)), ((0, -1), (0, 1), (0, 1)), ((0, -1), (0, 1), (0, -1)), ((0, -1), (0, -1), (0, 1)), ((0, -1), (0, -1), (0, -1)), ((0, 0), (1, 0), (1, 1)), ((0, 0), (-1, 0), (1, 1))]
def tr : ZV := ((0, 0), (0, 0), (0, 0))
def fL : Fin 9 → List (Fin 10) := ![[0, 2, 3, 1], [0, 1, 5, 4], [0, 8, 9, 2], [0, 4, 8], [1, 3, 7, 5], [2, 6, 7, 3], [2, 9, 6], [4, 5, 7, 6], [4, 6, 9, 8]]
def fGL : Fin 9 → List (Fin 9) := ![[2, 5, 4, 1], [0, 4, 7, 3], [3, 8, 6, 0], [1, 8, 2], [0, 5, 7, 1], [6, 7, 4, 0], [2, 8, 5], [1, 4, 5, 8], [7, 6, 2, 3]]
def fML : Fin 9 → List ZP := ![[(-6, 4), (-6, 4), (-6, 4), (-6, 4)], [(-6, 4), (-6, 4), (-6, 4), (-2, 2)], [(2, -1), (-3, 2), (2, -1), (-6, 4)], [(-2, 2), (2, -1), (2, -1)], [(-6, 4), (-6, 4), (-6, 4), (-6, 4)], [(-2, 2), (-6, 4), (-6, 4), (-6, 4)], [(2, -1), (2, -1), (-2, 2)], [(-6, 4), (-6, 4), (-6, 4), (-6, 4)], [(-6, 4), (2, -1), (-3, 2), (2, -1)]]
def fG (j : Fin 9) (k : ℕ) : Fin 9 := (fGL j).getD k 0
def fM (j : Fin 9) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 1 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (56, 108) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (56, 108) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PY

namespace PDod
def sA : Fin 12 → ZV := ![((0, 1), (1, 0), (0, 0)), ((0, 1), (0, 0), (1, 1)), ((0, 0), (0, 1), (1, 0)), ((0, 1), (0, 0), (-1, -1)), ((0, 0), (1, 1), (0, -1)), ((1, 1), (0, -1), (0, 0)), ((0, 0), (-1, -1), (0, 1)), ((0, 0), (-1, -1), (0, -1)), ((-1, -1), (0, 1), (0, 0)), ((0, -1), (0, 0), (1, 1)), ((0, -1), (0, 0), (-1, -1)), ((-1, -1), (0, -1), (0, 0))]
def sB : Fin 12 → ZP := ![(1, 2), (2, 3), (1, 2), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3)]
def sP : Fin 20 → ZV := ![((0, 1), (0, 1), (0, 1)), ((0, 1), (0, 1), (0, -1)), ((0, 1), (0, -1), (0, 1)), ((0, 1), (0, -1), (0, -1)), ((0, -1), (0, 1), (0, 1)), ((0, -1), (0, 1), (0, -1)), ((0, -1), (0, -1), (0, 1)), ((0, -1), (0, -1), (0, -1)), ((0, 0), (1, 0), (1, 1)), ((1, 0), (1, 1), (0, 0)), ((1, 1), (0, 0), (1, 0)), ((0, 0), (1, 0), (-1, -1)), ((1, 0), (-1, -1), (0, 0)), ((-1, -1), (0, 0), (1, 0)), ((0, 0), (-1, 0), (1, 1)), ((-1, 0), (1, 1), (0, 0)), ((1, 1), (0, 0), (-1, 0)), ((0, 0), (-1, 0), (-1, -1)), ((-1, 0), (-1, -1), (0, 0)), ((-1, -1), (0, 0), (-1, 0))]
def tr : ZV := ((0, 0), (0, 0), (0, 0))
def fL : Fin 12 → List (Fin 20) := ![[0, 10, 16, 1, 9], [0, 8, 14, 2, 10], [0, 9, 15, 4, 8], [1, 16, 3, 17, 11], [1, 11, 5, 15, 9], [2, 12, 3, 16, 10], [2, 14, 6, 18, 12], [3, 12, 18, 7, 17], [4, 15, 5, 19, 13], [4, 13, 6, 14, 8], [5, 11, 17, 7, 19], [6, 13, 19, 7, 18]]
def fGL : Fin 12 → List (Fin 12) := ![[1, 5, 3, 4, 2], [2, 9, 6, 5, 0], [0, 4, 8, 9, 1], [0, 5, 7, 10, 4], [3, 10, 8, 2, 0], [6, 7, 3, 0, 1], [1, 9, 11, 7, 5], [5, 6, 11, 10, 3], [2, 4, 10, 11, 9], [8, 11, 6, 1, 2], [4, 3, 7, 11, 8], [9, 8, 10, 7, 6]]
def fML : Fin 12 → List ZP := ![[(2, -1), (2, -1), (2, -1), (2, -1), (-1, 1)], [(2, -1), (-3, 2), (-3, 2), (-3, 2), (2, -1)], [(-1, 1), (2, -1), (2, -1), (2, -1), (2, -1)], [(2, -1), (-3, 2), (-3, 2), (-3, 2), (-3, 2)], [(-3, 2), (-3, 2), (-3, 2), (2, -1), (2, -1)], [(-3, 2), (-3, 2), (-3, 2), (2, -1), (-3, 2)], [(-3, 2), (-3, 2), (-3, 2), (-3, 2), (-3, 2)], [(-3, 2), (-3, 2), (-3, 2), (-3, 2), (-3, 2)], [(2, -1), (-3, 2), (-3, 2), (-3, 2), (-3, 2)], [(-3, 2), (-3, 2), (-3, 2), (-3, 2), (2, -1)], [(-3, 2), (-3, 2), (-3, 2), (-3, 2), (-3, 2)], [(-3, 2), (-3, 2), (-3, 2), (-3, 2), (-3, 2)]]
def fG (j : Fin 12) (k : ℕ) : Fin 12 := (fGL j).getD k 0
def fM (j : Fin 12) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 1 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (96, 168) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (96, 168) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PDod

namespace POcta
def sA : Fin 8 → ZV := ![((2, 3), (2, 3), (2, 3)), ((2, 3), (2, 3), (-2, -3)), ((2, 3), (-2, -3), (2, 3)), ((2, 3), (-2, -3), (-2, -3)), ((-2, -3), (2, 3), (2, 3)), ((-2, -3), (2, 3), (-2, -3)), ((-2, -3), (-2, -3), (2, 3)), ((-2, -3), (-2, -3), (-2, -3))]
def sB : Fin 8 → ZP := ![(5, 8), (5, 8), (5, 8), (5, 8), (5, 8), (5, 8), (5, 8), (5, 8)]
def sP : Fin 6 → ZV := ![((1, 1), (0, 0), (0, 0)), ((-1, -1), (0, 0), (0, 0)), ((0, 0), (1, 1), (0, 0)), ((0, 0), (-1, -1), (0, 0)), ((0, 0), (0, 0), (1, 1)), ((0, 0), (0, 0), (-1, -1))]
def tr : ZV := ((0, 0), (0, 0), (0, 0))
def fL : Fin 8 → List (Fin 6) := ![[0, 2, 4], [0, 5, 2], [0, 4, 3], [0, 3, 5], [1, 4, 2], [1, 2, 5], [1, 3, 4], [1, 5, 3]]
def fGL : Fin 8 → List (Fin 8) := ![[1, 4, 2], [3, 5, 0], [0, 6, 3], [2, 7, 1], [6, 0, 5], [4, 1, 7], [7, 2, 4], [5, 3, 6]]
def fML : Fin 8 → List ZP := ![[(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)]]
def fG (j : Fin 8) (k : ℕ) : Fin 8 := (fGL j).getD k 0
def fM (j : Fin 8) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 2 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (40, 64) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (40, 64) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end POcta

namespace PIco
def sA : Fin 20 → ZV := ![((1, 0), (1, 0), (1, 0)), ((0, 0), (0, 1), (-1, 1)), ((-1, 1), (0, 0), (0, 1)), ((1, -1), (0, 0), (0, 1)), ((-1, 0), (1, 0), (1, 0)), ((0, 1), (-1, 1), (0, 0)), ((0, 0), (0, 1), (1, -1)), ((1, 0), (1, 0), (-1, 0)), ((1, 0), (-1, 0), (1, 0)), ((0, 1), (1, -1), (0, 0)), ((-1, 0), (1, 0), (-1, 0)), ((-1, 1), (0, 0), (0, -1)), ((1, -1), (0, 0), (0, -1)), ((0, 0), (0, -1), (-1, 1)), ((1, 0), (-1, 0), (-1, 0)), ((0, 0), (0, -1), (1, -1)), ((-1, 0), (-1, 0), (1, 0)), ((0, -1), (-1, 1), (0, 0)), ((0, -1), (1, -1), (0, 0)), ((-1, 0), (-1, 0), (-1, 0))]
def sB : Fin 20 → ZP := ![(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
def sP : Fin 12 → ZV := ![((0, 0), (1, 0), (0, 1)), ((1, 0), (0, 1), (0, 0)), ((0, 1), (0, 0), (1, 0)), ((0, 0), (1, 0), (0, -1)), ((1, 0), (0, -1), (0, 0)), ((0, -1), (0, 0), (1, 0)), ((0, 0), (-1, 0), (0, 1)), ((-1, 0), (0, 1), (0, 0)), ((0, 1), (0, 0), (-1, 0)), ((0, 0), (-1, 0), (0, -1)), ((-1, 0), (0, -1), (0, 0)), ((0, -1), (0, 0), (-1, 0))]
def tr : ZV := ((0, 0), (0, 0), (0, 0))
def fL : Fin 20 → List (Fin 12) := ![[0, 2, 1], [0, 1, 7], [0, 6, 2], [0, 5, 6], [0, 7, 5], [1, 2, 8], [1, 3, 7], [1, 8, 3], [2, 6, 4], [2, 4, 8], [3, 11, 7], [3, 8, 9], [3, 9, 11], [4, 6, 10], [4, 9, 8], [4, 10, 9], [5, 10, 6], [5, 7, 11], [5, 11, 10], [9, 10, 11]]
def fGL : Fin 20 → List (Fin 20) := ![[2, 5, 1], [0, 6, 4], [3, 8, 0], [4, 16, 2], [1, 17, 3], [0, 9, 7], [7, 10, 1], [5, 11, 6], [2, 13, 9], [8, 14, 5], [12, 17, 6], [7, 14, 12], [11, 19, 10], [8, 16, 15], [15, 11, 9], [13, 19, 14], [18, 13, 3], [4, 10, 18], [17, 19, 16], [15, 18, 12]]
def fML : Fin 20 → List ZP := ![[(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)]]
def fG (j : Fin 20) (k : ℕ) : Fin 20 := (fGL j).getD k 0
def fM (j : Fin 20) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 1 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (40, 40) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (40, 40) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PIco

namespace PCapT0
def sA : Fin 4 → ZV := ![((-1, 0), (0, 0), (0, 0)), ((0, 1), (0, 1), (0, 1)), ((0, 1), (0, -1), (0, 1)), ((1, -1), (0, 0), (0, -1))]
def sB : Fin 4 → ZP := ![(-1, 1), (-1, 1), (-1, 1), (2, -1)]
def sP : Fin 4 → ZV := ![((1, -1), (0, 0), (1, 0)), ((1, -1), (1, 0), (0, 0)), ((1, -1), (-1, 0), (0, 0)), ((1, 0), (0, 0), (1, -1))]
def tr : ZV := ((-1, 1), (0, 0), (0, 1))
def fL : Fin 4 → List (Fin 4) := ![[0, 1, 2], [0, 3, 1], [0, 2, 3], [1, 3, 2]]
def fGL : Fin 4 → List (Fin 4) := ![[1, 3, 2], [2, 3, 0], [0, 3, 1], [1, 2, 0]]
def fML : Fin 4 → List ZP := ![[(-2, 2), (-4, 4), (-2, 2)], [(-1, 1), (-2, 2), (-2, 2)], [(-2, 2), (-2, 2), (-1, 1)], [(-2, 2), (-2, 2), (-4, 4)]]
def fG (j : Fin 4) (k : ℕ) : Fin 4 := (fGL j).getD k 0
def fM (j : Fin 4) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 2 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (0, 2) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (0, 2) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PCapT0

namespace PCapT1
def sA : Fin 4 → ZV := ![((1, 0), (0, 0), (0, 0)), ((0, -1), (0, 1), (0, 1)), ((0, -1), (0, -1), (0, 1)), ((-1, 1), (0, 0), (0, -1))]
def sB : Fin 4 → ZP := ![(-1, 1), (-1, 1), (-1, 1), (2, -1)]
def sP : Fin 4 → ZV := ![((-1, 1), (0, 0), (1, 0)), ((-1, 1), (1, 0), (0, 0)), ((-1, 1), (-1, 0), (0, 0)), ((-1, 0), (0, 0), (1, -1))]
def tr : ZV := ((1, -1), (0, 0), (0, 1))
def fL : Fin 4 → List (Fin 4) := ![[0, 2, 1], [0, 1, 3], [0, 3, 2], [1, 2, 3]]
def fGL : Fin 4 → List (Fin 4) := ![[2, 3, 1], [0, 3, 2], [1, 3, 0], [0, 2, 1]]
def fML : Fin 4 → List ZP := ![[(-2, 2), (-4, 4), (-2, 2)], [(-2, 2), (-2, 2), (-1, 1)], [(-1, 1), (-2, 2), (-2, 2)], [(-4, 4), (-2, 2), (-2, 2)]]
def fG (j : Fin 4) (k : ℕ) : Fin 4 := (fGL j).getD k 0
def fM (j : Fin 4) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 2 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (0, 2) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (0, 2) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PCapT1

namespace PCapT2
def sA : Fin 4 → ZV := ![((1, 0), (0, 0), (0, 0)), ((0, -1), (0, -1), (0, -1)), ((0, -1), (0, 1), (0, -1)), ((-1, 1), (0, 0), (0, 1))]
def sB : Fin 4 → ZP := ![(-1, 1), (-1, 1), (-1, 1), (2, -1)]
def sP : Fin 4 → ZV := ![((-1, 1), (0, 0), (-1, 0)), ((-1, 1), (-1, 0), (0, 0)), ((-1, 1), (1, 0), (0, 0)), ((-1, 0), (0, 0), (-1, 1))]
def tr : ZV := ((1, -1), (0, 0), (0, -1))
def fL : Fin 4 → List (Fin 4) := ![[0, 2, 1], [0, 1, 3], [0, 3, 2], [1, 2, 3]]
def fGL : Fin 4 → List (Fin 4) := ![[2, 3, 1], [0, 3, 2], [1, 3, 0], [0, 2, 1]]
def fML : Fin 4 → List ZP := ![[(-2, 2), (-4, 4), (-2, 2)], [(-2, 2), (-2, 2), (-1, 1)], [(-1, 1), (-2, 2), (-2, 2)], [(-4, 4), (-2, 2), (-2, 2)]]
def fG (j : Fin 4) (k : ℕ) : Fin 4 := (fGL j).getD k 0
def fM (j : Fin 4) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 2 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (0, 2) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (0, 2) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PCapT2

namespace PCapT3
def sA : Fin 4 → ZV := ![((-1, 0), (0, 0), (0, 0)), ((0, 1), (0, -1), (0, -1)), ((0, 1), (0, 1), (0, -1)), ((1, -1), (0, 0), (0, 1))]
def sB : Fin 4 → ZP := ![(-1, 1), (-1, 1), (-1, 1), (2, -1)]
def sP : Fin 4 → ZV := ![((1, -1), (0, 0), (-1, 0)), ((1, -1), (-1, 0), (0, 0)), ((1, -1), (1, 0), (0, 0)), ((1, 0), (0, 0), (-1, 1))]
def tr : ZV := ((-1, 1), (0, 0), (0, -1))
def fL : Fin 4 → List (Fin 4) := ![[0, 1, 2], [0, 3, 1], [0, 2, 3], [1, 3, 2]]
def fGL : Fin 4 → List (Fin 4) := ![[1, 3, 2], [2, 3, 0], [0, 3, 1], [1, 2, 0]]
def fML : Fin 4 → List ZP := ![[(-2, 2), (-4, 4), (-2, 2)], [(-1, 1), (-2, 2), (-2, 2)], [(-2, 2), (-2, 2), (-1, 1)], [(-2, 2), (-2, 2), (-4, 4)]]
def fG (j : Fin 4) (k : ℕ) : Fin 4 := (fGL j).getD k 0
def fM (j : Fin 4) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 2 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (0, 2) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (0, 2) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PCapT3

namespace PCapT4
def sA : Fin 4 → ZV := ![((0, 0), (-1, 0), (0, 0)), ((0, 1), (0, 1), (0, 1)), ((0, 1), (0, 1), (0, -1)), ((0, -1), (1, -1), (0, 0))]
def sB : Fin 4 → ZP := ![(-1, 1), (-1, 1), (-1, 1), (2, -1)]
def sP : Fin 4 → ZV := ![((1, 0), (1, -1), (0, 0)), ((0, 0), (1, -1), (1, 0)), ((0, 0), (1, -1), (-1, 0)), ((1, -1), (1, 0), (0, 0))]
def tr : ZV := ((0, 1), (-1, 1), (0, 0))
def fL : Fin 4 → List (Fin 4) := ![[0, 1, 2], [0, 3, 1], [0, 2, 3], [1, 3, 2]]
def fGL : Fin 4 → List (Fin 4) := ![[1, 3, 2], [2, 3, 0], [0, 3, 1], [1, 2, 0]]
def fML : Fin 4 → List ZP := ![[(-2, 2), (-4, 4), (-2, 2)], [(-1, 1), (-2, 2), (-2, 2)], [(-2, 2), (-2, 2), (-1, 1)], [(-2, 2), (-2, 2), (-4, 4)]]
def fG (j : Fin 4) (k : ℕ) : Fin 4 := (fGL j).getD k 0
def fM (j : Fin 4) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 2 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (0, 2) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (0, 2) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PCapT4

namespace PCapT5
def sA : Fin 4 → ZV := ![((0, 0), (1, 0), (0, 0)), ((0, 1), (0, -1), (0, 1)), ((0, 1), (0, -1), (0, -1)), ((0, -1), (-1, 1), (0, 0))]
def sB : Fin 4 → ZP := ![(-1, 1), (-1, 1), (-1, 1), (2, -1)]
def sP : Fin 4 → ZV := ![((1, 0), (-1, 1), (0, 0)), ((0, 0), (-1, 1), (1, 0)), ((0, 0), (-1, 1), (-1, 0)), ((1, -1), (-1, 0), (0, 0))]
def tr : ZV := ((0, 1), (1, -1), (0, 0))
def fL : Fin 4 → List (Fin 4) := ![[0, 2, 1], [0, 1, 3], [0, 3, 2], [1, 2, 3]]
def fGL : Fin 4 → List (Fin 4) := ![[2, 3, 1], [0, 3, 2], [1, 3, 0], [0, 2, 1]]
def fML : Fin 4 → List ZP := ![[(-2, 2), (-4, 4), (-2, 2)], [(-2, 2), (-2, 2), (-1, 1)], [(-1, 1), (-2, 2), (-2, 2)], [(-4, 4), (-2, 2), (-2, 2)]]
def fG (j : Fin 4) (k : ℕ) : Fin 4 := (fGL j).getD k 0
def fM (j : Fin 4) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 2 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (0, 2) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (0, 2) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PCapT5

namespace PCapT6
def sA : Fin 4 → ZV := ![((0, 0), (1, 0), (0, 0)), ((0, -1), (0, -1), (0, -1)), ((0, -1), (0, -1), (0, 1)), ((0, 1), (-1, 1), (0, 0))]
def sB : Fin 4 → ZP := ![(-1, 1), (-1, 1), (-1, 1), (2, -1)]
def sP : Fin 4 → ZV := ![((-1, 0), (-1, 1), (0, 0)), ((0, 0), (-1, 1), (-1, 0)), ((0, 0), (-1, 1), (1, 0)), ((-1, 1), (-1, 0), (0, 0))]
def tr : ZV := ((0, -1), (1, -1), (0, 0))
def fL : Fin 4 → List (Fin 4) := ![[0, 2, 1], [0, 1, 3], [0, 3, 2], [1, 2, 3]]
def fGL : Fin 4 → List (Fin 4) := ![[2, 3, 1], [0, 3, 2], [1, 3, 0], [0, 2, 1]]
def fML : Fin 4 → List ZP := ![[(-2, 2), (-4, 4), (-2, 2)], [(-2, 2), (-2, 2), (-1, 1)], [(-1, 1), (-2, 2), (-2, 2)], [(-4, 4), (-2, 2), (-2, 2)]]
def fG (j : Fin 4) (k : ℕ) : Fin 4 := (fGL j).getD k 0
def fM (j : Fin 4) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 2 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (0, 2) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (0, 2) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PCapT6

namespace PCapT7
def sA : Fin 4 → ZV := ![((0, 0), (-1, 0), (0, 0)), ((0, -1), (0, 1), (0, -1)), ((0, -1), (0, 1), (0, 1)), ((0, 1), (1, -1), (0, 0))]
def sB : Fin 4 → ZP := ![(-1, 1), (-1, 1), (-1, 1), (2, -1)]
def sP : Fin 4 → ZV := ![((-1, 0), (1, -1), (0, 0)), ((0, 0), (1, -1), (-1, 0)), ((0, 0), (1, -1), (1, 0)), ((-1, 1), (1, 0), (0, 0))]
def tr : ZV := ((0, -1), (-1, 1), (0, 0))
def fL : Fin 4 → List (Fin 4) := ![[0, 1, 2], [0, 3, 1], [0, 2, 3], [1, 3, 2]]
def fGL : Fin 4 → List (Fin 4) := ![[1, 3, 2], [2, 3, 0], [0, 3, 1], [1, 2, 0]]
def fML : Fin 4 → List ZP := ![[(-2, 2), (-4, 4), (-2, 2)], [(-1, 1), (-2, 2), (-2, 2)], [(-2, 2), (-2, 2), (-1, 1)], [(-2, 2), (-2, 2), (-4, 4)]]
def fG (j : Fin 4) (k : ℕ) : Fin 4 := (fGL j).getD k 0
def fM (j : Fin 4) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 2 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (0, 2) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (0, 2) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PCapT7

namespace PCapT8
def sA : Fin 4 → ZV := ![((0, 0), (0, 0), (-1, 0)), ((0, 1), (0, 1), (0, 1)), ((0, -1), (0, 1), (0, 1)), ((0, 0), (0, -1), (1, -1))]
def sB : Fin 4 → ZP := ![(-1, 1), (-1, 1), (-1, 1), (2, -1)]
def sP : Fin 4 → ZV := ![((0, 0), (1, 0), (1, -1)), ((1, 0), (0, 0), (1, -1)), ((-1, 0), (0, 0), (1, -1)), ((0, 0), (1, -1), (1, 0))]
def tr : ZV := ((0, 0), (0, 1), (-1, 1))
def fL : Fin 4 → List (Fin 4) := ![[0, 1, 2], [0, 3, 1], [0, 2, 3], [1, 3, 2]]
def fGL : Fin 4 → List (Fin 4) := ![[1, 3, 2], [2, 3, 0], [0, 3, 1], [1, 2, 0]]
def fML : Fin 4 → List ZP := ![[(-2, 2), (-4, 4), (-2, 2)], [(-1, 1), (-2, 2), (-2, 2)], [(-2, 2), (-2, 2), (-1, 1)], [(-2, 2), (-2, 2), (-4, 4)]]
def fG (j : Fin 4) (k : ℕ) : Fin 4 := (fGL j).getD k 0
def fM (j : Fin 4) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 2 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (0, 2) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (0, 2) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PCapT8

namespace PCapT9
def sA : Fin 4 → ZV := ![((0, 0), (0, 0), (1, 0)), ((0, 1), (0, 1), (0, -1)), ((0, -1), (0, 1), (0, -1)), ((0, 0), (0, -1), (-1, 1))]
def sB : Fin 4 → ZP := ![(-1, 1), (-1, 1), (-1, 1), (2, -1)]
def sP : Fin 4 → ZV := ![((0, 0), (1, 0), (-1, 1)), ((1, 0), (0, 0), (-1, 1)), ((-1, 0), (0, 0), (-1, 1)), ((0, 0), (1, -1), (-1, 0))]
def tr : ZV := ((0, 0), (0, 1), (1, -1))
def fL : Fin 4 → List (Fin 4) := ![[0, 2, 1], [0, 1, 3], [0, 3, 2], [1, 2, 3]]
def fGL : Fin 4 → List (Fin 4) := ![[2, 3, 1], [0, 3, 2], [1, 3, 0], [0, 2, 1]]
def fML : Fin 4 → List ZP := ![[(-2, 2), (-4, 4), (-2, 2)], [(-2, 2), (-2, 2), (-1, 1)], [(-1, 1), (-2, 2), (-2, 2)], [(-4, 4), (-2, 2), (-2, 2)]]
def fG (j : Fin 4) (k : ℕ) : Fin 4 := (fGL j).getD k 0
def fM (j : Fin 4) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 2 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (0, 2) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (0, 2) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PCapT9

namespace PCapT10
def sA : Fin 4 → ZV := ![((0, 0), (0, 0), (1, 0)), ((0, -1), (0, -1), (0, -1)), ((0, 1), (0, -1), (0, -1)), ((0, 0), (0, 1), (-1, 1))]
def sB : Fin 4 → ZP := ![(-1, 1), (-1, 1), (-1, 1), (2, -1)]
def sP : Fin 4 → ZV := ![((0, 0), (-1, 0), (-1, 1)), ((-1, 0), (0, 0), (-1, 1)), ((1, 0), (0, 0), (-1, 1)), ((0, 0), (-1, 1), (-1, 0))]
def tr : ZV := ((0, 0), (0, -1), (1, -1))
def fL : Fin 4 → List (Fin 4) := ![[0, 2, 1], [0, 1, 3], [0, 3, 2], [1, 2, 3]]
def fGL : Fin 4 → List (Fin 4) := ![[2, 3, 1], [0, 3, 2], [1, 3, 0], [0, 2, 1]]
def fML : Fin 4 → List ZP := ![[(-2, 2), (-4, 4), (-2, 2)], [(-2, 2), (-2, 2), (-1, 1)], [(-1, 1), (-2, 2), (-2, 2)], [(-4, 4), (-2, 2), (-2, 2)]]
def fG (j : Fin 4) (k : ℕ) : Fin 4 := (fGL j).getD k 0
def fM (j : Fin 4) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 2 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (0, 2) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (0, 2) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PCapT10

namespace PCapT11
def sA : Fin 4 → ZV := ![((0, 0), (0, 0), (-1, 0)), ((0, -1), (0, -1), (0, 1)), ((0, 1), (0, -1), (0, 1)), ((0, 0), (0, 1), (1, -1))]
def sB : Fin 4 → ZP := ![(-1, 1), (-1, 1), (-1, 1), (2, -1)]
def sP : Fin 4 → ZV := ![((0, 0), (-1, 0), (1, -1)), ((-1, 0), (0, 0), (1, -1)), ((1, 0), (0, 0), (1, -1)), ((0, 0), (-1, 1), (1, 0))]
def tr : ZV := ((0, 0), (0, -1), (-1, 1))
def fL : Fin 4 → List (Fin 4) := ![[0, 1, 2], [0, 3, 1], [0, 2, 3], [1, 3, 2]]
def fGL : Fin 4 → List (Fin 4) := ![[1, 3, 2], [2, 3, 0], [0, 3, 1], [1, 2, 0]]
def fML : Fin 4 → List ZP := ![[(-2, 2), (-4, 4), (-2, 2)], [(-1, 1), (-2, 2), (-2, 2)], [(-2, 2), (-2, 2), (-1, 1)], [(-2, 2), (-2, 2), (-4, 4)]]
def fG (j : Fin 4) (k : ℕ) : Fin 4 := (fGL j).getD k 0
def fM (j : Fin 4) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 2 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (0, 2) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (0, 2) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PCapT11

namespace PP
def sA : Fin 5 → ZV := ![((0, 0), (0, 0), (-1, 0)), ((1, 0), (1, 0), (1, 0)), ((1, 0), (-1, 0), (1, 0)), ((-1, 0), (1, 0), (1, 0)), ((-1, 0), (-1, 0), (1, 0))]
def sB : Fin 5 → ZP := ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]
def sP : Fin 5 → ZV := ![((2, 0), (0, 0), (-1, 0)), ((-2, 0), (0, 0), (-1, 0)), ((0, 0), (2, 0), (-1, 0)), ((0, 0), (-2, 0), (-1, 0)), ((0, 0), (0, 0), (1, 0))]
def tr : ZV := ((0, 0), (0, 0), (1, 0))
def fL : Fin 5 → List (Fin 5) := ![[0, 3, 1, 2], [0, 2, 4], [0, 4, 3], [1, 4, 2], [1, 3, 4]]
def fGL : Fin 5 → List (Fin 5) := ![[2, 4, 3, 1], [0, 3, 2], [1, 4, 0], [4, 1, 0], [0, 2, 3]]
def fML : Fin 5 → List ZP := ![[(2, 0), (2, 0), (2, 0), (2, 0)], [(2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0)], [(1, 0), (1, 0), (2, 0)], [(2, 0), (1, 0), (1, 0)]]
def fG (j : Fin 5) (k : ℕ) : Fin 5 := (fGL j).getD k 0
def fM (j : Fin 5) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 1 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (32, 0) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (32, 0) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PP

namespace PQ
def sA : Fin 4 → ZV := ![((1, 0), (1, 0), (0, 0)), ((1, 0), (0, 0), (1, 0)), ((0, 0), (1, 0), (1, 0)), ((-1, 0), (-1, 0), (-1, 0))]
def sB : Fin 4 → ZP := ![(2, 0), (2, 0), (2, 0), (1, 0)]
def sP : Fin 4 → ZV := ![((1, 0), (1, 0), (1, 0)), ((5, 0), (-3, 0), (-3, 0)), ((-3, 0), (5, 0), (-3, 0)), ((-3, 0), (-3, 0), (5, 0))]
def tr : ZV := ((-1, 0), (-1, 0), (-1, 0))
def fL : Fin 4 → List (Fin 4) := ![[0, 1, 2], [0, 3, 1], [0, 2, 3], [1, 3, 2]]
def fGL : Fin 4 → List (Fin 4) := ![[1, 3, 2], [2, 3, 0], [0, 3, 1], [1, 2, 0]]
def fML : Fin 4 → List ZP := ![[(4, 0), (8, 0), (4, 0)], [(4, 0), (8, 0), (4, 0)], [(4, 0), (8, 0), (4, 0)], [(8, 0), (8, 0), (8, 0)]]
def fG (j : Fin 4) (k : ℕ) : Fin 4 := (fGL j).getD k 0
def fM (j : Fin 4) (k : ℕ) : ZP := (fML j).getD k (0, 0)

set_option maxHeartbeats 0 in
theorem fan : ZFan sA sB sP fL fG fM 1 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  in_poly := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel
  order := by decide +kernel
  distinct := by decide +kernel

set_option maxHeartbeats 0 in
theorem total : ∑ j, ∑ k ∈ Finset.Ico 1 ((fL j).length - 1), zvDet (zfc sP fL j 0) (zfc sP fL j k) (zfc sP fL j (k + 1)) =
    (256, 0) := by decide +kernel

/-- The piece in the common frame: the solid translated by `tr`. -/
noncomputable def S : Set R3 := piece tr sA sB

theorem volume_S : volume S = ENNReal.ofReal (ev (256, 0) / 6) := by
  rw [S, volume_piece]; exact volume_sol_eq fan _ total
end PQ
set_option maxHeartbeats 0 in
theorem sep_Roofxp_Roofxm : volume (PRoofxp.S ∩ PRoofxm.S) = 0 :=
  piece_inter_null PRoofxp.fan PRoofxm.fan PRoofxp.tr PRoofxm.tr ((-1, -1), (0, 1), (0, 0)) (0, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Roofxp_Roofyp : volume (PRoofxp.S ∩ PRoofyp.S) = 0 :=
  piece_inter_null PRoofxp.fan PRoofyp.fan PRoofxp.tr PRoofyp.tr ((-1, -1), (0, 1), (0, 0)) (0, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Roofxp_Roofym : volume (PRoofxp.S ∩ PRoofym.S) = 0 :=
  piece_inter_null PRoofxp.fan PRoofym.fan PRoofxp.tr PRoofym.tr ((-1, -1), (0, -1), (0, 0)) (0, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Roofxp_Roofzp : volume (PRoofxp.S ∩ PRoofzp.S) = 0 :=
  piece_inter_null PRoofxp.fan PRoofzp.fan PRoofxp.tr PRoofzp.tr ((-1, 0), (0, 0), (0, 1)) (1, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Roofxp_Roofzm : volume (PRoofxp.S ∩ PRoofzm.S) = 0 :=
  piece_inter_null PRoofxp.fan PRoofzm.fan PRoofxp.tr PRoofzm.tr ((-1, 0), (0, 0), (0, -1)) (1, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Roofxm_Roofyp : volume (PRoofxm.S ∩ PRoofyp.S) = 0 :=
  piece_inter_null PRoofxm.fan PRoofyp.fan PRoofxm.tr PRoofyp.tr ((1, 1), (0, 1), (0, 0)) (0, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Roofxm_Roofym : volume (PRoofxm.S ∩ PRoofym.S) = 0 :=
  piece_inter_null PRoofxm.fan PRoofym.fan PRoofxm.tr PRoofym.tr ((1, 1), (0, -1), (0, 0)) (0, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Roofxm_Roofzp : volume (PRoofxm.S ∩ PRoofzp.S) = 0 :=
  piece_inter_null PRoofxm.fan PRoofzp.fan PRoofxm.tr PRoofzp.tr ((1, 0), (0, 0), (0, 1)) (1, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Roofxm_Roofzm : volume (PRoofxm.S ∩ PRoofzm.S) = 0 :=
  piece_inter_null PRoofxm.fan PRoofzm.fan PRoofxm.tr PRoofzm.tr ((1, 0), (0, 0), (0, -1)) (1, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Roofyp_Roofym : volume (PRoofyp.S ∩ PRoofym.S) = 0 :=
  piece_inter_null PRoofyp.fan PRoofym.fan PRoofyp.tr PRoofym.tr ((0, 0), (-1, -1), (0, 1)) (0, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Roofyp_Roofzp : volume (PRoofyp.S ∩ PRoofzp.S) = 0 :=
  piece_inter_null PRoofyp.fan PRoofzp.fan PRoofyp.tr PRoofzp.tr ((0, 0), (-1, -1), (0, 1)) (0, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Roofyp_Roofzm : volume (PRoofyp.S ∩ PRoofzm.S) = 0 :=
  piece_inter_null PRoofyp.fan PRoofzm.fan PRoofyp.tr PRoofzm.tr ((0, 0), (-1, -1), (0, -1)) (0, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Roofym_Roofzp : volume (PRoofym.S ∩ PRoofzp.S) = 0 :=
  piece_inter_null PRoofym.fan PRoofzp.fan PRoofym.tr PRoofzp.tr ((0, 0), (1, 1), (0, 1)) (0, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Roofym_Roofzm : volume (PRoofym.S ∩ PRoofzm.S) = 0 :=
  piece_inter_null PRoofym.fan PRoofzm.fan PRoofym.tr PRoofzm.tr ((0, 0), (1, 1), (0, -1)) (0, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Roofzp_Roofzm : volume (PRoofzp.S ∩ PRoofzm.S) = 0 :=
  piece_inter_null PRoofzp.fan PRoofzm.fan PRoofzp.tr PRoofzm.tr ((0, 1), (0, 0), (-1, -1)) (0, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Ico_CapT0 : volume (PIco.S ∩ PCapT0.S) = 0 :=
  piece_inter_null PIco.fan PCapT0.fan PIco.tr PCapT0.tr ((-1, 1), (0, 0), (0, 1)) (1, 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Ico_CapT1 : volume (PIco.S ∩ PCapT1.S) = 0 :=
  piece_inter_null PIco.fan PCapT1.fan PIco.tr PCapT1.tr ((1, -1), (0, 0), (0, 1)) (1, 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Ico_CapT2 : volume (PIco.S ∩ PCapT2.S) = 0 :=
  piece_inter_null PIco.fan PCapT2.fan PIco.tr PCapT2.tr ((1, -1), (0, 0), (0, -1)) (1, 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Ico_CapT3 : volume (PIco.S ∩ PCapT3.S) = 0 :=
  piece_inter_null PIco.fan PCapT3.fan PIco.tr PCapT3.tr ((-1, 1), (0, 0), (0, -1)) (1, 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Ico_CapT4 : volume (PIco.S ∩ PCapT4.S) = 0 :=
  piece_inter_null PIco.fan PCapT4.fan PIco.tr PCapT4.tr ((0, 1), (-1, 1), (0, 0)) (1, 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Ico_CapT5 : volume (PIco.S ∩ PCapT5.S) = 0 :=
  piece_inter_null PIco.fan PCapT5.fan PIco.tr PCapT5.tr ((0, 1), (1, -1), (0, 0)) (1, 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Ico_CapT6 : volume (PIco.S ∩ PCapT6.S) = 0 :=
  piece_inter_null PIco.fan PCapT6.fan PIco.tr PCapT6.tr ((0, -1), (1, -1), (0, 0)) (1, 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Ico_CapT7 : volume (PIco.S ∩ PCapT7.S) = 0 :=
  piece_inter_null PIco.fan PCapT7.fan PIco.tr PCapT7.tr ((0, -1), (-1, 1), (0, 0)) (1, 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Ico_CapT8 : volume (PIco.S ∩ PCapT8.S) = 0 :=
  piece_inter_null PIco.fan PCapT8.fan PIco.tr PCapT8.tr ((0, 0), (0, 1), (-1, 1)) (1, 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Ico_CapT9 : volume (PIco.S ∩ PCapT9.S) = 0 :=
  piece_inter_null PIco.fan PCapT9.fan PIco.tr PCapT9.tr ((0, 0), (0, 1), (1, -1)) (1, 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Ico_CapT10 : volume (PIco.S ∩ PCapT10.S) = 0 :=
  piece_inter_null PIco.fan PCapT10.fan PIco.tr PCapT10.tr ((0, 0), (0, -1), (1, -1)) (1, 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_Ico_CapT11 : volume (PIco.S ∩ PCapT11.S) = 0 :=
  piece_inter_null PIco.fan PCapT11.fan PIco.tr PCapT11.tr ((0, 0), (0, -1), (-1, 1)) (1, 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT0_CapT1 : volume (PCapT0.S ∩ PCapT1.S) = 0 :=
  piece_inter_null PCapT0.fan PCapT1.fan PCapT0.tr PCapT1.tr ((-1, 0), (0, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT0_CapT2 : volume (PCapT0.S ∩ PCapT2.S) = 0 :=
  piece_inter_null PCapT0.fan PCapT2.fan PCapT0.tr PCapT2.tr ((-1, 0), (0, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT0_CapT3 : volume (PCapT0.S ∩ PCapT3.S) = 0 :=
  piece_inter_null PCapT0.fan PCapT3.fan PCapT0.tr PCapT3.tr ((1, -1), (0, 0), (0, -1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT0_CapT4 : volume (PCapT0.S ∩ PCapT4.S) = 0 :=
  piece_inter_null PCapT0.fan PCapT4.fan PCapT0.tr PCapT4.tr ((1, -1), (0, 0), (0, -1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT0_CapT5 : volume (PCapT0.S ∩ PCapT5.S) = 0 :=
  piece_inter_null PCapT0.fan PCapT5.fan PCapT0.tr PCapT5.tr ((1, -1), (0, 0), (0, -1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT0_CapT6 : volume (PCapT0.S ∩ PCapT6.S) = 0 :=
  piece_inter_null PCapT0.fan PCapT6.fan PCapT0.tr PCapT6.tr ((-1, 0), (0, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT0_CapT7 : volume (PCapT0.S ∩ PCapT7.S) = 0 :=
  piece_inter_null PCapT0.fan PCapT7.fan PCapT0.tr PCapT7.tr ((-1, 0), (0, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT0_CapT8 : volume (PCapT0.S ∩ PCapT8.S) = 0 :=
  piece_inter_null PCapT0.fan PCapT8.fan PCapT0.tr PCapT8.tr ((1, -1), (0, 0), (0, -1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT0_CapT9 : volume (PCapT0.S ∩ PCapT9.S) = 0 :=
  piece_inter_null PCapT0.fan PCapT9.fan PCapT0.tr PCapT9.tr ((1, -1), (0, 0), (0, -1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT0_CapT10 : volume (PCapT0.S ∩ PCapT10.S) = 0 :=
  piece_inter_null PCapT0.fan PCapT10.fan PCapT0.tr PCapT10.tr ((1, -1), (0, 0), (0, -1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT0_CapT11 : volume (PCapT0.S ∩ PCapT11.S) = 0 :=
  piece_inter_null PCapT0.fan PCapT11.fan PCapT0.tr PCapT11.tr ((1, -1), (0, 0), (0, -1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT1_CapT2 : volume (PCapT1.S ∩ PCapT2.S) = 0 :=
  piece_inter_null PCapT1.fan PCapT2.fan PCapT1.tr PCapT2.tr ((-1, 1), (0, 0), (0, -1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT1_CapT3 : volume (PCapT1.S ∩ PCapT3.S) = 0 :=
  piece_inter_null PCapT1.fan PCapT3.fan PCapT1.tr PCapT3.tr ((1, 0), (0, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT1_CapT4 : volume (PCapT1.S ∩ PCapT4.S) = 0 :=
  piece_inter_null PCapT1.fan PCapT4.fan PCapT1.tr PCapT4.tr ((1, 0), (0, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT1_CapT5 : volume (PCapT1.S ∩ PCapT5.S) = 0 :=
  piece_inter_null PCapT1.fan PCapT5.fan PCapT1.tr PCapT5.tr ((1, 0), (0, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT1_CapT6 : volume (PCapT1.S ∩ PCapT6.S) = 0 :=
  piece_inter_null PCapT1.fan PCapT6.fan PCapT1.tr PCapT6.tr ((-1, 1), (0, 0), (0, -1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT1_CapT7 : volume (PCapT1.S ∩ PCapT7.S) = 0 :=
  piece_inter_null PCapT1.fan PCapT7.fan PCapT1.tr PCapT7.tr ((-1, 1), (0, 0), (0, -1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT1_CapT8 : volume (PCapT1.S ∩ PCapT8.S) = 0 :=
  piece_inter_null PCapT1.fan PCapT8.fan PCapT1.tr PCapT8.tr ((-1, 1), (0, 0), (0, -1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT1_CapT9 : volume (PCapT1.S ∩ PCapT9.S) = 0 :=
  piece_inter_null PCapT1.fan PCapT9.fan PCapT1.tr PCapT9.tr ((-1, 1), (0, 0), (0, -1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT1_CapT10 : volume (PCapT1.S ∩ PCapT10.S) = 0 :=
  piece_inter_null PCapT1.fan PCapT10.fan PCapT1.tr PCapT10.tr ((-1, 1), (0, 0), (0, -1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT1_CapT11 : volume (PCapT1.S ∩ PCapT11.S) = 0 :=
  piece_inter_null PCapT1.fan PCapT11.fan PCapT1.tr PCapT11.tr ((-1, 1), (0, 0), (0, -1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT2_CapT3 : volume (PCapT2.S ∩ PCapT3.S) = 0 :=
  piece_inter_null PCapT2.fan PCapT3.fan PCapT2.tr PCapT3.tr ((1, 0), (0, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT2_CapT4 : volume (PCapT2.S ∩ PCapT4.S) = 0 :=
  piece_inter_null PCapT2.fan PCapT4.fan PCapT2.tr PCapT4.tr ((1, 0), (0, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT2_CapT5 : volume (PCapT2.S ∩ PCapT5.S) = 0 :=
  piece_inter_null PCapT2.fan PCapT5.fan PCapT2.tr PCapT5.tr ((1, 0), (0, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT2_CapT6 : volume (PCapT2.S ∩ PCapT6.S) = 0 :=
  piece_inter_null PCapT2.fan PCapT6.fan PCapT2.tr PCapT6.tr ((-1, 1), (0, 0), (0, 1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT2_CapT7 : volume (PCapT2.S ∩ PCapT7.S) = 0 :=
  piece_inter_null PCapT2.fan PCapT7.fan PCapT2.tr PCapT7.tr ((-1, 1), (0, 0), (0, 1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT2_CapT8 : volume (PCapT2.S ∩ PCapT8.S) = 0 :=
  piece_inter_null PCapT2.fan PCapT8.fan PCapT2.tr PCapT8.tr ((-1, 1), (0, 0), (0, 1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT2_CapT9 : volume (PCapT2.S ∩ PCapT9.S) = 0 :=
  piece_inter_null PCapT2.fan PCapT9.fan PCapT2.tr PCapT9.tr ((-1, 1), (0, 0), (0, 1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT2_CapT10 : volume (PCapT2.S ∩ PCapT10.S) = 0 :=
  piece_inter_null PCapT2.fan PCapT10.fan PCapT2.tr PCapT10.tr ((-1, 1), (0, 0), (0, 1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT2_CapT11 : volume (PCapT2.S ∩ PCapT11.S) = 0 :=
  piece_inter_null PCapT2.fan PCapT11.fan PCapT2.tr PCapT11.tr ((-1, 1), (0, 0), (0, 1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT3_CapT4 : volume (PCapT3.S ∩ PCapT4.S) = 0 :=
  piece_inter_null PCapT3.fan PCapT4.fan PCapT3.tr PCapT4.tr ((1, -1), (0, 0), (0, 1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT3_CapT5 : volume (PCapT3.S ∩ PCapT5.S) = 0 :=
  piece_inter_null PCapT3.fan PCapT5.fan PCapT3.tr PCapT5.tr ((1, -1), (0, 0), (0, 1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT3_CapT6 : volume (PCapT3.S ∩ PCapT6.S) = 0 :=
  piece_inter_null PCapT3.fan PCapT6.fan PCapT3.tr PCapT6.tr ((-1, 0), (0, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT3_CapT7 : volume (PCapT3.S ∩ PCapT7.S) = 0 :=
  piece_inter_null PCapT3.fan PCapT7.fan PCapT3.tr PCapT7.tr ((-1, 0), (0, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT3_CapT8 : volume (PCapT3.S ∩ PCapT8.S) = 0 :=
  piece_inter_null PCapT3.fan PCapT8.fan PCapT3.tr PCapT8.tr ((1, -1), (0, 0), (0, 1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT3_CapT9 : volume (PCapT3.S ∩ PCapT9.S) = 0 :=
  piece_inter_null PCapT3.fan PCapT9.fan PCapT3.tr PCapT9.tr ((1, -1), (0, 0), (0, 1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT3_CapT10 : volume (PCapT3.S ∩ PCapT10.S) = 0 :=
  piece_inter_null PCapT3.fan PCapT10.fan PCapT3.tr PCapT10.tr ((1, -1), (0, 0), (0, 1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT3_CapT11 : volume (PCapT3.S ∩ PCapT11.S) = 0 :=
  piece_inter_null PCapT3.fan PCapT11.fan PCapT3.tr PCapT11.tr ((1, -1), (0, 0), (0, 1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT4_CapT5 : volume (PCapT4.S ∩ PCapT5.S) = 0 :=
  piece_inter_null PCapT4.fan PCapT5.fan PCapT4.tr PCapT5.tr ((0, 0), (-1, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT4_CapT6 : volume (PCapT4.S ∩ PCapT6.S) = 0 :=
  piece_inter_null PCapT4.fan PCapT6.fan PCapT4.tr PCapT6.tr ((0, 0), (-1, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT4_CapT7 : volume (PCapT4.S ∩ PCapT7.S) = 0 :=
  piece_inter_null PCapT4.fan PCapT7.fan PCapT4.tr PCapT7.tr ((0, -1), (1, -1), (0, 0)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT4_CapT8 : volume (PCapT4.S ∩ PCapT8.S) = 0 :=
  piece_inter_null PCapT4.fan PCapT8.fan PCapT4.tr PCapT8.tr ((0, -1), (1, -1), (0, 0)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT4_CapT9 : volume (PCapT4.S ∩ PCapT9.S) = 0 :=
  piece_inter_null PCapT4.fan PCapT9.fan PCapT4.tr PCapT9.tr ((0, -1), (1, -1), (0, 0)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT4_CapT10 : volume (PCapT4.S ∩ PCapT10.S) = 0 :=
  piece_inter_null PCapT4.fan PCapT10.fan PCapT4.tr PCapT10.tr ((0, 0), (-1, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT4_CapT11 : volume (PCapT4.S ∩ PCapT11.S) = 0 :=
  piece_inter_null PCapT4.fan PCapT11.fan PCapT4.tr PCapT11.tr ((0, 0), (-1, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT5_CapT6 : volume (PCapT5.S ∩ PCapT6.S) = 0 :=
  piece_inter_null PCapT5.fan PCapT6.fan PCapT5.tr PCapT6.tr ((0, -1), (-1, 1), (0, 0)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT5_CapT7 : volume (PCapT5.S ∩ PCapT7.S) = 0 :=
  piece_inter_null PCapT5.fan PCapT7.fan PCapT5.tr PCapT7.tr ((0, 0), (1, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT5_CapT8 : volume (PCapT5.S ∩ PCapT8.S) = 0 :=
  piece_inter_null PCapT5.fan PCapT8.fan PCapT5.tr PCapT8.tr ((0, 0), (1, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT5_CapT9 : volume (PCapT5.S ∩ PCapT9.S) = 0 :=
  piece_inter_null PCapT5.fan PCapT9.fan PCapT5.tr PCapT9.tr ((0, 0), (1, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT5_CapT10 : volume (PCapT5.S ∩ PCapT10.S) = 0 :=
  piece_inter_null PCapT5.fan PCapT10.fan PCapT5.tr PCapT10.tr ((0, -1), (-1, 1), (0, 0)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT5_CapT11 : volume (PCapT5.S ∩ PCapT11.S) = 0 :=
  piece_inter_null PCapT5.fan PCapT11.fan PCapT5.tr PCapT11.tr ((0, -1), (-1, 1), (0, 0)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT6_CapT7 : volume (PCapT6.S ∩ PCapT7.S) = 0 :=
  piece_inter_null PCapT6.fan PCapT7.fan PCapT6.tr PCapT7.tr ((0, 0), (1, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT6_CapT8 : volume (PCapT6.S ∩ PCapT8.S) = 0 :=
  piece_inter_null PCapT6.fan PCapT8.fan PCapT6.tr PCapT8.tr ((0, 0), (1, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT6_CapT9 : volume (PCapT6.S ∩ PCapT9.S) = 0 :=
  piece_inter_null PCapT6.fan PCapT9.fan PCapT6.tr PCapT9.tr ((0, 0), (1, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT6_CapT10 : volume (PCapT6.S ∩ PCapT10.S) = 0 :=
  piece_inter_null PCapT6.fan PCapT10.fan PCapT6.tr PCapT10.tr ((0, 1), (-1, 1), (0, 0)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT6_CapT11 : volume (PCapT6.S ∩ PCapT11.S) = 0 :=
  piece_inter_null PCapT6.fan PCapT11.fan PCapT6.tr PCapT11.tr ((0, 1), (-1, 1), (0, 0)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT7_CapT8 : volume (PCapT7.S ∩ PCapT8.S) = 0 :=
  piece_inter_null PCapT7.fan PCapT8.fan PCapT7.tr PCapT8.tr ((0, 1), (1, -1), (0, 0)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT7_CapT9 : volume (PCapT7.S ∩ PCapT9.S) = 0 :=
  piece_inter_null PCapT7.fan PCapT9.fan PCapT7.tr PCapT9.tr ((0, 1), (1, -1), (0, 0)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT7_CapT10 : volume (PCapT7.S ∩ PCapT10.S) = 0 :=
  piece_inter_null PCapT7.fan PCapT10.fan PCapT7.tr PCapT10.tr ((0, 0), (-1, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT7_CapT11 : volume (PCapT7.S ∩ PCapT11.S) = 0 :=
  piece_inter_null PCapT7.fan PCapT11.fan PCapT7.tr PCapT11.tr ((0, 0), (-1, 0), (0, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT8_CapT9 : volume (PCapT8.S ∩ PCapT9.S) = 0 :=
  piece_inter_null PCapT8.fan PCapT9.fan PCapT8.tr PCapT9.tr ((0, 0), (0, 0), (-1, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT8_CapT10 : volume (PCapT8.S ∩ PCapT10.S) = 0 :=
  piece_inter_null PCapT8.fan PCapT10.fan PCapT8.tr PCapT10.tr ((0, 0), (0, 0), (-1, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT8_CapT11 : volume (PCapT8.S ∩ PCapT11.S) = 0 :=
  piece_inter_null PCapT8.fan PCapT11.fan PCapT8.tr PCapT11.tr ((0, 0), (0, -1), (1, -1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT9_CapT10 : volume (PCapT9.S ∩ PCapT10.S) = 0 :=
  piece_inter_null PCapT9.fan PCapT10.fan PCapT9.tr PCapT10.tr ((0, 0), (0, -1), (-1, 1)) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT9_CapT11 : volume (PCapT9.S ∩ PCapT11.S) = 0 :=
  piece_inter_null PCapT9.fan PCapT11.fan PCapT9.tr PCapT11.tr ((0, 0), (0, 0), (1, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem sep_CapT10_CapT11 : volume (PCapT10.S ∩ PCapT11.S) = 0 :=
  piece_inter_null PCapT10.fan PCapT11.fan PCapT10.tr PCapT11.tr ((0, 0), (0, 0), (1, 0)) (0, 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-! ## Table 1: the volumes (true size: frame scaled by `1/2`; `P` by `√2/4`, `Q` by `√2/16`, `Q′` by `φ²/16`) -/

lemma ev_eq (a b : ℤ) : ev (a, b) = a + b * gold := rfl

lemma gold_pos : 0 < gold := lt_trans one_pos one_lt_gold

/-- The cube of edge `φ`: corners `(±φ/2, ±φ/2, ±φ/2)`. -/
noncomputable def cubeφ : Set R3 := (1 / 2 : ℝ) • PCube.S
/-- Euclid's roof on the top face of `cubeφ`, pointing in: the face and the ridge `(0, ±1/2, (φ − 1)/2)`. -/
noncomputable def roof : Set R3 := (1 / 2 : ℝ) • PRoofzp.S
/-- `X`: the cube of edge `φ` minus one roof pointing in. -/
noncomputable def pieceX : Set R3 := (1 / 2 : ℝ) • (PCube.S \ PRoofzp.S)
/-- `Y`: the convex hull of `cubeφ` and the roof on its top face pointing out (ridge `(0, ±1/2, φ²/2)`). -/
noncomputable def pieceY : Set R3 := (1 / 2 : ℝ) • PY.S
/-- The six roofs pointing in, one on each face of the cube (Euclid's orientation, as in the dodecahedron). -/
noncomputable def roofs : Fin 6 → Set R3 := ![PRoofxp.S, PRoofxm.S, PRoofyp.S, PRoofym.S, PRoofzp.S, PRoofzm.S]
/-- `S`, the Dogstar: the cube of edge `φ` minus its six roofs pointing in. -/
noncomputable def dogstar : Set R3 := (1 / 2 : ℝ) • (PCube.S \ ⋃ i, roofs i)
/-- The dodecahedron of edge 1: `(±φ/2)³` and the cyclic `(0, ±1/2, ±φ²/2)`. -/
noncomputable def dodeca : Set R3 := (1 / 2 : ℝ) • PDod.S
/-- The icosahedron of edge 1: the cyclic `½(0, ±1, ±φ)`. -/
noncomputable def icosa : Set R3 := (1 / 2 : ℝ) • PIco.S
/-- The octahedron `|x| + |y| + |z| ≤ φ²/2` of edge `L = φ²/√2`. -/
noncomputable def octaL : Set R3 := (1 / 2 : ℝ) • POcta.S
/-- `A`, one Admiral Cap: the two tetrahedra from the corner `(0, 0, φ²/2)` of `octaL` to the two faces
`½(0, ±1, φ), ½(±φ, 0, 1)` of the icosahedron. -/
noncomputable def cap : Set R3 := (1 / 2 : ℝ) • (PCapT0.S ∪ PCapT1.S)
/-- `P`, the half octahedron of edge 1: corners `(±1/√2, 0, 0)`, `(0, ±1/√2, 0)`, `(0, 0, 1/√2)` (frame translated by
`(0, 0, 1)` before scaling). -/
noncomputable def pieceP : Set R3 := (√2 / 4) • PP.S
/-- `Q`, the face pyramid of the tetrahedron of edge 1 (centre and one face; frame translated). -/
noncomputable def pieceQ : Set R3 := (√2 / 16) • PQ.S
/-- `Q′`, the face pyramid of the tetrahedron of edge `L = φ²/√2`. -/
noncomputable def pieceQ' : Set R3 := (gold ^ 2 / 16) • PQ.S

theorem cube_volume : volume cubeφ = ENNReal.ofReal (gold ^ 3) := by
  rw [cubeφ, vol_smul (by norm_num) PCube.volume_S]; congr 1; rw [ev_eq]; push_cast
  linear_combination (-(gold + 1)) * gold_sq

/-- **Euclid's roof has volume `(1 + 3φ/2)/6`.** -/
theorem roof_volume : volume roof = ENNReal.ofReal ((1 + 3 * gold / 2) / 6) := by
  rw [roof, vol_smul (by norm_num) PRoofzp.volume_S]; congr 1; rw [ev_eq]; push_cast; ring

set_option maxHeartbeats 0 in
theorem roofzp_sub : PRoofzp.S ⊆ PCube.S :=
  piece_subset PRoofzp.fan PRoofzp.tr PCube.tr (A' := PCube.sA) (B' := PCube.sB) (by decide +kernel) (by decide +kernel)

lemma meas_S {n : ℕ} (t : ZV) (A : Fin n → ZV) (B : Fin n → ZP) : NullMeasurableSet (piece t A B) volume :=
  (piece_meas t A B).nullMeasurableSet

/-- **`X` has volume `φ³ − (1 + 3φ/2)/6`.** -/
theorem X_volume : volume pieceX = ENNReal.ofReal (gold ^ 3 - (1 + 3 * gold / 2) / 6) := by
  have h : volume (PCube.S \ PRoofzp.S) = ENNReal.ofReal (ev (48, 96) / 6 - ev (8, 12) / 6) := by
    rw [measure_sdiff roofzp_sub (meas_S _ _ _) (by rw [PRoofzp.volume_S]; exact ENNReal.ofReal_ne_top),
      PCube.volume_S, PRoofzp.volume_S, ENNReal.ofReal_sub _ (div_nonneg (ev_nonneg (by decide)) (by norm_num))]
  rw [pieceX, vol_smul (by norm_num) h]; congr 1; rw [ev_eq, ev_eq]; push_cast
  linear_combination (-(gold + 1)) * gold_sq

/-- **`Y` has volume `φ³ + (1 + 3φ/2)/6`.** -/
theorem Y_volume : volume pieceY = ENNReal.ofReal (gold ^ 3 + (1 + 3 * gold / 2) / 6) := by
  rw [pieceY, vol_smul (by norm_num) PY.volume_S]; congr 1; rw [ev_eq]; push_cast
  linear_combination (-(gold + 1)) * gold_sq

set_option maxHeartbeats 0 in
theorem Roofxp_sub : PRoofxp.S ⊆ PCube.S :=
  piece_subset PRoofxp.fan PRoofxp.tr PCube.tr (A' := PCube.sA) (B' := PCube.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem Roofxm_sub : PRoofxm.S ⊆ PCube.S :=
  piece_subset PRoofxm.fan PRoofxm.tr PCube.tr (A' := PCube.sA) (B' := PCube.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem Roofyp_sub : PRoofyp.S ⊆ PCube.S :=
  piece_subset PRoofyp.fan PRoofyp.tr PCube.tr (A' := PCube.sA) (B' := PCube.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem Roofym_sub : PRoofym.S ⊆ PCube.S :=
  piece_subset PRoofym.fan PRoofym.tr PCube.tr (A' := PCube.sA) (B' := PCube.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem Roofzp_sub : PRoofzp.S ⊆ PCube.S :=
  piece_subset PRoofzp.fan PRoofzp.tr PCube.tr (A' := PCube.sA) (B' := PCube.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem Roofzm_sub : PRoofzm.S ⊆ PCube.S :=
  piece_subset PRoofzm.fan PRoofzm.tr PCube.tr (A' := PCube.sA) (B' := PCube.sB) (by decide +kernel) (by decide +kernel)


theorem roofs_pairwise : Pairwise (Function.onFun (AEDisjoint volume) roofs) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact sep_Roofxp_Roofxm
  · exact sep_Roofxp_Roofyp
  · exact sep_Roofxp_Roofym
  · exact sep_Roofxp_Roofzp
  · exact sep_Roofxp_Roofzm
  · exact AEDisjoint.symm sep_Roofxp_Roofxm
  · exact absurd rfl hij
  · exact sep_Roofxm_Roofyp
  · exact sep_Roofxm_Roofym
  · exact sep_Roofxm_Roofzp
  · exact sep_Roofxm_Roofzm
  · exact AEDisjoint.symm sep_Roofxp_Roofyp
  · exact AEDisjoint.symm sep_Roofxm_Roofyp
  · exact absurd rfl hij
  · exact sep_Roofyp_Roofym
  · exact sep_Roofyp_Roofzp
  · exact sep_Roofyp_Roofzm
  · exact AEDisjoint.symm sep_Roofxp_Roofym
  · exact AEDisjoint.symm sep_Roofxm_Roofym
  · exact AEDisjoint.symm sep_Roofyp_Roofym
  · exact absurd rfl hij
  · exact sep_Roofym_Roofzp
  · exact sep_Roofym_Roofzm
  · exact AEDisjoint.symm sep_Roofxp_Roofzp
  · exact AEDisjoint.symm sep_Roofxm_Roofzp
  · exact AEDisjoint.symm sep_Roofyp_Roofzp
  · exact AEDisjoint.symm sep_Roofym_Roofzp
  · exact absurd rfl hij
  · exact sep_Roofzp_Roofzm
  · exact AEDisjoint.symm sep_Roofxp_Roofzm
  · exact AEDisjoint.symm sep_Roofxm_Roofzm
  · exact AEDisjoint.symm sep_Roofyp_Roofzm
  · exact AEDisjoint.symm sep_Roofym_Roofzm
  · exact AEDisjoint.symm sep_Roofzp_Roofzm
  · exact absurd rfl hij

lemma roofs_vol (i : Fin 6) : volume (roofs i) = ENNReal.ofReal (ev (8, 12) / 6) := by
  fin_cases i
  · exact PRoofxp.volume_S
  · exact PRoofxm.volume_S
  · exact PRoofyp.volume_S
  · exact PRoofym.volume_S
  · exact PRoofzp.volume_S
  · exact PRoofzm.volume_S

lemma roofs_meas (i : Fin 6) : NullMeasurableSet (roofs i) volume := by
  fin_cases i <;> exact meas_S _ _ _

lemma roofs_sub : (⋃ i, roofs i) ⊆ PCube.S := by
  refine Set.iUnion_subset fun i => ?_
  fin_cases i
  · exact Roofxp_sub
  · exact Roofxm_sub
  · exact Roofyp_sub
  · exact Roofym_sub
  · exact Roofzp_sub
  · exact Roofzm_sub

/-- **The Dogstar `S` has volume `φ/2`.** -/
theorem dogstar_volume : volume dogstar = ENNReal.ofReal (gold / 2) := by
  have hu : volume (⋃ i, roofs i) = ENNReal.ofReal (6 * (ev (8, 12) / 6)) := by
    rw [measure_iUnion₀ roofs_pairwise roofs_meas, tsum_fintype]
    simp only [roofs_vol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  have h : volume (PCube.S \ ⋃ i, roofs i) = ENNReal.ofReal (ev (48, 96) / 6 - 6 * (ev (8, 12) / 6)) := by
    rw [measure_sdiff roofs_sub (NullMeasurableSet.iUnion roofs_meas) (by rw [hu]; exact ENNReal.ofReal_ne_top), hu,
      PCube.volume_S, ENNReal.ofReal_sub _ (by have := ev_nonneg (x := (8, 12)) (by decide); positivity)]
  rw [dogstar, vol_smul (by norm_num) h]; congr 1; rw [ev_eq, ev_eq]; push_cast; ring

/-- The dodecahedron of edge 1 has volume `2 + 7φ/2` (`= (15 + 7√5)/4`). -/
theorem dodeca_volume : volume dodeca = ENNReal.ofReal (2 + 7 * gold / 2) := by
  rw [dodeca, vol_smul (by norm_num) PDod.volume_S]; congr 1; rw [ev_eq]; push_cast; ring

/-- The icosahedron of edge 1 has volume `5φ²/6`. -/
theorem icosa_volume : volume icosa = ENNReal.ofReal (5 * gold ^ 2 / 6) := by
  rw [icosa, vol_smul (by norm_num) PIco.volume_S]; congr 1; rw [ev_eq]; push_cast
  linear_combination (-5 / 6 : ℝ) * gold_sq

/-- The octahedron of edge `L = φ²/√2` has volume `φ⁶/6`. -/
theorem octaL_volume : volume octaL = ENNReal.ofReal (gold ^ 6 / 6) := by
  rw [octaL, vol_smul (by norm_num) POcta.volume_S]; congr 1; rw [ev_eq]; push_cast
  linear_combination (-(gold ^ 4 + gold ^ 3 + 2 * gold ^ 2 + 3 * gold + 5) / 6) * gold_sq

/-- **The Admiral Cap `A` has volume `φ/12`.** -/
theorem cap_volume : volume cap = ENNReal.ofReal (gold / 12) := by
  have h : volume (PCapT0.S ∪ PCapT1.S) = ENNReal.ofReal (ev (0, 2) / 6 + ev (0, 2) / 6) := by
    rw [measure_union₀ (s := PCapT0.S) (t := PCapT1.S) (meas_S _ _ _) sep_CapT0_CapT1, PCapT0.volume_S, PCapT1.volume_S,
      ENNReal.ofReal_add (div_nonneg (ev_nonneg (by decide)) (by norm_num))
        (div_nonneg (ev_nonneg (by decide)) (by norm_num))]
  rw [cap, vol_smul (by norm_num) h]; congr 1; rw [ev_eq]; push_cast; ring

/-- **`P` has volume `√2/6`.** -/
theorem P_volume : volume pieceP = ENNReal.ofReal (√2 / 6) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [pieceP, vol_smul (by positivity) PP.volume_S]; congr 1; rw [ev_eq]; push_cast
  linear_combination (√2 / 12) * h2

/-- **`Q` has volume `√2/48`.** -/
theorem Q_volume : volume pieceQ = ENNReal.ofReal (√2 / 48) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [pieceQ, vol_smul (by positivity) PQ.volume_S]; congr 1; rw [ev_eq]; push_cast
  linear_combination (√2 / 96) * h2

/-- **`Q′` has volume `φ⁶/96`.** -/
theorem Q'_volume : volume pieceQ' = ENNReal.ofReal (gold ^ 6 / 96) := by
  rw [pieceQ', vol_smul (by have := gold_pos; positivity) PQ.volume_S]; congr 1; rw [ev_eq]; push_cast; ring

/-! ## The octahedron of edge `L` is the icosahedron and the six Admiral Caps (twelve tetrahedra) -/

/-- The icosahedron and the twelve tetrahedra of the six caps (in the frame of twice the size); caps `k` is parts
`2k + 1, 2k + 2`, the images of the cap round `(0, 0, φ²)` under the cyclic permutations and the central symmetry. -/
noncomputable def parts : Fin 13 → Set R3 := ![PIco.S, PCapT0.S, PCapT1.S, PCapT2.S, PCapT3.S, PCapT4.S, PCapT5.S, PCapT6.S, PCapT7.S, PCapT8.S, PCapT9.S, PCapT10.S, PCapT11.S]

set_option maxHeartbeats 0 in
theorem Ico_subO : PIco.S ⊆ POcta.S :=
  piece_subset PIco.fan PIco.tr POcta.tr (A' := POcta.sA) (B' := POcta.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem CapT0_subO : PCapT0.S ⊆ POcta.S :=
  piece_subset PCapT0.fan PCapT0.tr POcta.tr (A' := POcta.sA) (B' := POcta.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem CapT1_subO : PCapT1.S ⊆ POcta.S :=
  piece_subset PCapT1.fan PCapT1.tr POcta.tr (A' := POcta.sA) (B' := POcta.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem CapT2_subO : PCapT2.S ⊆ POcta.S :=
  piece_subset PCapT2.fan PCapT2.tr POcta.tr (A' := POcta.sA) (B' := POcta.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem CapT3_subO : PCapT3.S ⊆ POcta.S :=
  piece_subset PCapT3.fan PCapT3.tr POcta.tr (A' := POcta.sA) (B' := POcta.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem CapT4_subO : PCapT4.S ⊆ POcta.S :=
  piece_subset PCapT4.fan PCapT4.tr POcta.tr (A' := POcta.sA) (B' := POcta.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem CapT5_subO : PCapT5.S ⊆ POcta.S :=
  piece_subset PCapT5.fan PCapT5.tr POcta.tr (A' := POcta.sA) (B' := POcta.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem CapT6_subO : PCapT6.S ⊆ POcta.S :=
  piece_subset PCapT6.fan PCapT6.tr POcta.tr (A' := POcta.sA) (B' := POcta.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem CapT7_subO : PCapT7.S ⊆ POcta.S :=
  piece_subset PCapT7.fan PCapT7.tr POcta.tr (A' := POcta.sA) (B' := POcta.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem CapT8_subO : PCapT8.S ⊆ POcta.S :=
  piece_subset PCapT8.fan PCapT8.tr POcta.tr (A' := POcta.sA) (B' := POcta.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem CapT9_subO : PCapT9.S ⊆ POcta.S :=
  piece_subset PCapT9.fan PCapT9.tr POcta.tr (A' := POcta.sA) (B' := POcta.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem CapT10_subO : PCapT10.S ⊆ POcta.S :=
  piece_subset PCapT10.fan PCapT10.tr POcta.tr (A' := POcta.sA) (B' := POcta.sB) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem CapT11_subO : PCapT11.S ⊆ POcta.S :=
  piece_subset PCapT11.fan PCapT11.tr POcta.tr (A' := POcta.sA) (B' := POcta.sB) (by decide +kernel) (by decide +kernel)


theorem parts_pairwise : Pairwise (Function.onFun (AEDisjoint volume) parts) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact sep_Ico_CapT0
  · exact sep_Ico_CapT1
  · exact sep_Ico_CapT2
  · exact sep_Ico_CapT3
  · exact sep_Ico_CapT4
  · exact sep_Ico_CapT5
  · exact sep_Ico_CapT6
  · exact sep_Ico_CapT7
  · exact sep_Ico_CapT8
  · exact sep_Ico_CapT9
  · exact sep_Ico_CapT10
  · exact sep_Ico_CapT11
  · exact AEDisjoint.symm sep_Ico_CapT0
  · exact absurd rfl hij
  · exact sep_CapT0_CapT1
  · exact sep_CapT0_CapT2
  · exact sep_CapT0_CapT3
  · exact sep_CapT0_CapT4
  · exact sep_CapT0_CapT5
  · exact sep_CapT0_CapT6
  · exact sep_CapT0_CapT7
  · exact sep_CapT0_CapT8
  · exact sep_CapT0_CapT9
  · exact sep_CapT0_CapT10
  · exact sep_CapT0_CapT11
  · exact AEDisjoint.symm sep_Ico_CapT1
  · exact AEDisjoint.symm sep_CapT0_CapT1
  · exact absurd rfl hij
  · exact sep_CapT1_CapT2
  · exact sep_CapT1_CapT3
  · exact sep_CapT1_CapT4
  · exact sep_CapT1_CapT5
  · exact sep_CapT1_CapT6
  · exact sep_CapT1_CapT7
  · exact sep_CapT1_CapT8
  · exact sep_CapT1_CapT9
  · exact sep_CapT1_CapT10
  · exact sep_CapT1_CapT11
  · exact AEDisjoint.symm sep_Ico_CapT2
  · exact AEDisjoint.symm sep_CapT0_CapT2
  · exact AEDisjoint.symm sep_CapT1_CapT2
  · exact absurd rfl hij
  · exact sep_CapT2_CapT3
  · exact sep_CapT2_CapT4
  · exact sep_CapT2_CapT5
  · exact sep_CapT2_CapT6
  · exact sep_CapT2_CapT7
  · exact sep_CapT2_CapT8
  · exact sep_CapT2_CapT9
  · exact sep_CapT2_CapT10
  · exact sep_CapT2_CapT11
  · exact AEDisjoint.symm sep_Ico_CapT3
  · exact AEDisjoint.symm sep_CapT0_CapT3
  · exact AEDisjoint.symm sep_CapT1_CapT3
  · exact AEDisjoint.symm sep_CapT2_CapT3
  · exact absurd rfl hij
  · exact sep_CapT3_CapT4
  · exact sep_CapT3_CapT5
  · exact sep_CapT3_CapT6
  · exact sep_CapT3_CapT7
  · exact sep_CapT3_CapT8
  · exact sep_CapT3_CapT9
  · exact sep_CapT3_CapT10
  · exact sep_CapT3_CapT11
  · exact AEDisjoint.symm sep_Ico_CapT4
  · exact AEDisjoint.symm sep_CapT0_CapT4
  · exact AEDisjoint.symm sep_CapT1_CapT4
  · exact AEDisjoint.symm sep_CapT2_CapT4
  · exact AEDisjoint.symm sep_CapT3_CapT4
  · exact absurd rfl hij
  · exact sep_CapT4_CapT5
  · exact sep_CapT4_CapT6
  · exact sep_CapT4_CapT7
  · exact sep_CapT4_CapT8
  · exact sep_CapT4_CapT9
  · exact sep_CapT4_CapT10
  · exact sep_CapT4_CapT11
  · exact AEDisjoint.symm sep_Ico_CapT5
  · exact AEDisjoint.symm sep_CapT0_CapT5
  · exact AEDisjoint.symm sep_CapT1_CapT5
  · exact AEDisjoint.symm sep_CapT2_CapT5
  · exact AEDisjoint.symm sep_CapT3_CapT5
  · exact AEDisjoint.symm sep_CapT4_CapT5
  · exact absurd rfl hij
  · exact sep_CapT5_CapT6
  · exact sep_CapT5_CapT7
  · exact sep_CapT5_CapT8
  · exact sep_CapT5_CapT9
  · exact sep_CapT5_CapT10
  · exact sep_CapT5_CapT11
  · exact AEDisjoint.symm sep_Ico_CapT6
  · exact AEDisjoint.symm sep_CapT0_CapT6
  · exact AEDisjoint.symm sep_CapT1_CapT6
  · exact AEDisjoint.symm sep_CapT2_CapT6
  · exact AEDisjoint.symm sep_CapT3_CapT6
  · exact AEDisjoint.symm sep_CapT4_CapT6
  · exact AEDisjoint.symm sep_CapT5_CapT6
  · exact absurd rfl hij
  · exact sep_CapT6_CapT7
  · exact sep_CapT6_CapT8
  · exact sep_CapT6_CapT9
  · exact sep_CapT6_CapT10
  · exact sep_CapT6_CapT11
  · exact AEDisjoint.symm sep_Ico_CapT7
  · exact AEDisjoint.symm sep_CapT0_CapT7
  · exact AEDisjoint.symm sep_CapT1_CapT7
  · exact AEDisjoint.symm sep_CapT2_CapT7
  · exact AEDisjoint.symm sep_CapT3_CapT7
  · exact AEDisjoint.symm sep_CapT4_CapT7
  · exact AEDisjoint.symm sep_CapT5_CapT7
  · exact AEDisjoint.symm sep_CapT6_CapT7
  · exact absurd rfl hij
  · exact sep_CapT7_CapT8
  · exact sep_CapT7_CapT9
  · exact sep_CapT7_CapT10
  · exact sep_CapT7_CapT11
  · exact AEDisjoint.symm sep_Ico_CapT8
  · exact AEDisjoint.symm sep_CapT0_CapT8
  · exact AEDisjoint.symm sep_CapT1_CapT8
  · exact AEDisjoint.symm sep_CapT2_CapT8
  · exact AEDisjoint.symm sep_CapT3_CapT8
  · exact AEDisjoint.symm sep_CapT4_CapT8
  · exact AEDisjoint.symm sep_CapT5_CapT8
  · exact AEDisjoint.symm sep_CapT6_CapT8
  · exact AEDisjoint.symm sep_CapT7_CapT8
  · exact absurd rfl hij
  · exact sep_CapT8_CapT9
  · exact sep_CapT8_CapT10
  · exact sep_CapT8_CapT11
  · exact AEDisjoint.symm sep_Ico_CapT9
  · exact AEDisjoint.symm sep_CapT0_CapT9
  · exact AEDisjoint.symm sep_CapT1_CapT9
  · exact AEDisjoint.symm sep_CapT2_CapT9
  · exact AEDisjoint.symm sep_CapT3_CapT9
  · exact AEDisjoint.symm sep_CapT4_CapT9
  · exact AEDisjoint.symm sep_CapT5_CapT9
  · exact AEDisjoint.symm sep_CapT6_CapT9
  · exact AEDisjoint.symm sep_CapT7_CapT9
  · exact AEDisjoint.symm sep_CapT8_CapT9
  · exact absurd rfl hij
  · exact sep_CapT9_CapT10
  · exact sep_CapT9_CapT11
  · exact AEDisjoint.symm sep_Ico_CapT10
  · exact AEDisjoint.symm sep_CapT0_CapT10
  · exact AEDisjoint.symm sep_CapT1_CapT10
  · exact AEDisjoint.symm sep_CapT2_CapT10
  · exact AEDisjoint.symm sep_CapT3_CapT10
  · exact AEDisjoint.symm sep_CapT4_CapT10
  · exact AEDisjoint.symm sep_CapT5_CapT10
  · exact AEDisjoint.symm sep_CapT6_CapT10
  · exact AEDisjoint.symm sep_CapT7_CapT10
  · exact AEDisjoint.symm sep_CapT8_CapT10
  · exact AEDisjoint.symm sep_CapT9_CapT10
  · exact absurd rfl hij
  · exact sep_CapT10_CapT11
  · exact AEDisjoint.symm sep_Ico_CapT11
  · exact AEDisjoint.symm sep_CapT0_CapT11
  · exact AEDisjoint.symm sep_CapT1_CapT11
  · exact AEDisjoint.symm sep_CapT2_CapT11
  · exact AEDisjoint.symm sep_CapT3_CapT11
  · exact AEDisjoint.symm sep_CapT4_CapT11
  · exact AEDisjoint.symm sep_CapT5_CapT11
  · exact AEDisjoint.symm sep_CapT6_CapT11
  · exact AEDisjoint.symm sep_CapT7_CapT11
  · exact AEDisjoint.symm sep_CapT8_CapT11
  · exact AEDisjoint.symm sep_CapT9_CapT11
  · exact AEDisjoint.symm sep_CapT10_CapT11
  · exact absurd rfl hij

lemma parts_sub : (⋃ i, parts i) ⊆ POcta.S := by
  refine Set.iUnion_subset fun i => ?_
  fin_cases i
  · exact Ico_subO
  · exact CapT0_subO
  · exact CapT1_subO
  · exact CapT2_subO
  · exact CapT3_subO
  · exact CapT4_subO
  · exact CapT5_subO
  · exact CapT6_subO
  · exact CapT7_subO
  · exact CapT8_subO
  · exact CapT9_subO
  · exact CapT10_subO
  · exact CapT11_subO

lemma parts_meas (i : Fin 13) : NullMeasurableSet (parts i) volume := by
  fin_cases i <;> exact meas_S _ _ _

lemma capT_vol (i : Fin 13) (hi : i ≠ 0) : volume (parts i) = ENNReal.ofReal (ev (0, 2) / 6) := by
  fin_cases i
  · exact absurd rfl hi
  · exact PCapT0.volume_S
  · exact PCapT1.volume_S
  · exact PCapT2.volume_S
  · exact PCapT3.volume_S
  · exact PCapT4.volume_S
  · exact PCapT5.volume_S
  · exact PCapT6.volume_S
  · exact PCapT7.volume_S
  · exact PCapT8.volume_S
  · exact PCapT9.volume_S
  · exact PCapT10.volume_S
  · exact PCapT11.volume_S

/-- **Lemma 4 / Table 1: the octahedron of edge `L` is, up to a null set, the icosahedron of edge 1 in Pacioli's
position and the six Admiral Caps** (twelve tetrahedra): all lie in the octahedron, meet pairwise in null sets, and
leave a null remainder. -/
theorem octa_decomp : (⋃ i, parts i) ⊆ POcta.S ∧ Pairwise (Function.onFun (AEDisjoint volume) parts) ∧
    volume (POcta.S \ ⋃ i, parts i) = 0 := by
  refine ⟨parts_sub, parts_pairwise, ?_⟩
  have hu : volume (⋃ i, parts i) = ENNReal.ofReal (ev (40, 64) / 6) := by
    rw [measure_iUnion₀ parts_pairwise parts_meas, tsum_fintype, Fin.sum_univ_succ]
    have : ∀ i : Fin 12, volume (parts i.succ) = ENNReal.ofReal (ev (0, 2) / 6) :=
      fun i => capT_vol i.succ (Fin.succ_ne_zero i)
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h0 : volume (parts 0) = ENNReal.ofReal (ev (40, 40) / 6) := PIco.volume_S
    rw [h0, show ((12 : ℕ) : ENNReal) = ENNReal.ofReal 12 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (div_nonneg (ev_nonneg (by decide)) (by norm_num))
        (mul_nonneg (by norm_num) (div_nonneg (ev_nonneg (by decide)) (by norm_num)))]
    congr 1; rw [ev_eq, ev_eq, ev_eq]; push_cast; ring
  rw [measure_sdiff parts_sub (NullMeasurableSet.iUnion parts_meas) (by rw [hu]; exact ENNReal.ofReal_ne_top), hu,
    POcta.volume_S, tsub_self]

/-! ## Table 1 caption: `A`, `S`, `X` are not convex; `P`, `Q`, `Q′`, `Y` are -/

theorem X_not_convex : ¬ Convex ℝ pieceX := by
  refine not_convex_of (by norm_num) (p := toR3 (evV ((0, 1), (0, 0), (1, 0))))
    (q := toR3 (evV ((0, -1), (0, 0), (1, 0)))) (m := toR3 (evV ((0, 0), (0, 0), (1, 0)))) ?_ ?_ ?_
    (evV_mid _ _ _ (by decide))
  · exact ⟨mem_piece_of _ (by decide +kernel), not_mem_piece_of _ (by decide +kernel)⟩
  · exact ⟨mem_piece_of _ (by decide +kernel), not_mem_piece_of _ (by decide +kernel)⟩
  · exact fun h => h.2 (mem_piece_of _ (by decide +kernel))

theorem dogstar_not_convex : ¬ Convex ℝ dogstar := by
  have hout : ∀ w : ZV, (∀ i, ∃ j, zpPos (zpSub (zvDot ((![PRoofxp.sA, PRoofxm.sA, PRoofyp.sA, PRoofym.sA,
      PRoofzp.sA, PRoofzm.sA] : Fin 6 → Fin 5 → ZV) i j) (zvSub w ((![PRoofxp.tr, PRoofxm.tr, PRoofyp.tr, PRoofym.tr,
      PRoofzp.tr, PRoofzm.tr] : Fin 6 → ZV) i))) ((![PRoofxp.sB, PRoofxm.sB, PRoofyp.sB, PRoofym.sB, PRoofzp.sB,
      PRoofzm.sB] : Fin 6 → Fin 5 → ZP) i j)) = true) → toR3 (evV w) ∉ ⋃ i, roofs i := by
    intro w h hw
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
    fin_cases i
    · exact not_mem_piece_of w (h 0) hi
    · exact not_mem_piece_of w (h 1) hi
    · exact not_mem_piece_of w (h 2) hi
    · exact not_mem_piece_of w (h 3) hi
    · exact not_mem_piece_of w (h 4) hi
    · exact not_mem_piece_of w (h 5) hi
  refine not_convex_of (by norm_num) (p := toR3 (evV ((1, 0), (1, 0), (1, 0))))
    (q := toR3 (evV ((-1, 0), (-1, 0), (1, 0)))) (m := toR3 (evV ((0, 0), (0, 0), (1, 0)))) ?_ ?_ ?_
    (evV_mid _ _ _ (by decide))
  · exact ⟨mem_piece_of _ (by decide +kernel), hout _ (by decide +kernel)⟩
  · exact ⟨mem_piece_of _ (by decide +kernel), hout _ (by decide +kernel)⟩
  · exact fun h => h.2 (Set.mem_iUnion.2 ⟨4, mem_piece_of (t := PRoofzp.tr) _ (by decide +kernel)⟩)

theorem cap_not_convex : ¬ Convex ℝ cap := by
  refine not_convex_of (by norm_num) (p := toR3 (evV ((0, 1), (0, 0), (1, 0))))
    (q := toR3 (evV ((0, -1), (0, 0), (1, 0)))) (m := toR3 (evV ((0, 0), (0, 0), (1, 0)))) ?_ ?_ ?_
    (evV_mid _ _ _ (by decide))
  · exact Or.inl (mem_piece_of _ (by decide +kernel))
  · exact Or.inr (mem_piece_of _ (by decide +kernel))
  · rintro (h | h)
    · exact not_mem_piece_of _ (by decide +kernel) h
    · exact not_mem_piece_of _ (by decide +kernel) h

theorem P_convex : Convex ℝ pieceP := (piece_convex _ _ _).smul _
theorem Q_convex : Convex ℝ pieceQ := (piece_convex _ _ _).smul _
theorem Q'_convex : Convex ℝ pieceQ' := (piece_convex _ _ _).smul _
theorem Y_convex : Convex ℝ pieceY := (piece_convex _ _ _).smul _

end DictoNesting.Mix057
