module

public import DictoNesting.Basic

@[expose] public section

/-!
# Two descriptions of one solid (roadmap L1, step b)

A solid given by face planes `a i · x ≤ b i` is the convex hull of the listed corners `p`, proved from two finite checks
evaluated by the kernel in `ℤ[φ]`:

* `triplesB`: for every three face planes with nonzero determinant `D`, their meeting point `N / D` (Cramer) is either
  strictly outside some face plane or equal to a listed corner;
* `boundB`: for each of the six directions `±e_r`, three face planes whose Cramer coefficients have the right signs, which
  bounds `± x_r` on the solid.

Proof: every extreme point of the solid has three active face planes with nonzero determinant (otherwise a nonzero direction
`d` is orthogonal to every active normal and `x ± ε d` stay in the solid); Cramer's rule then makes it the meeting point,
which `triplesB` sends to a listed corner. The solid is closed and bounded, so compact, and by the Krein–Milman theorem
(`closure_convexHull_extremePoints`) it is the closed convex hull of its extreme points, inside the hull of the corners.

With Claude (Anthropic). DICTO's roadmap, 10 Dec 2026.
-/

namespace DictoNesting

open DictoHeptahedraProof Set Filter Topology

variable {m n : ℕ}

/-- The Cramer numerator of three planes: `D x = N` at their meeting point. -/
def cramerN (a : Fin m → ZV) (b : Fin m → ZP) (i j k : Fin m) : ZV :=
  zvAdd (zvAdd (zvSmul (b i) (zvCross (a j) (a k))) (zvSmul (b j) (zvCross (a k) (a i)))) (zvSmul (b k) (zvCross (a i) (a j)))

/-- Exact check for one triple of planes. -/
def tripleOK (a : Fin m → ZV) (b : Fin m → ZP) (p : Fin n → ZV) (i j k : Fin m) : Bool :=
  let D := zvDet (a i) (a j) (a k)
  let N := cramerN a b i j k
  decide (D = (0, 0)) ||
  (List.finRange m).any (fun l => zpPos (zpMul (zpSub (zvDot (a l) N) (zpMul (b l) D)) D)) ||
  (List.finRange n).any (fun q => decide (zvSmul D (p q) = N))

/-- Exact check for every triple. -/
def triplesB (a : Fin m → ZV) (b : Fin m → ZP) (p : Fin n → ZV) : Bool :=
  (List.finRange m).all fun i => (List.finRange m).all fun j => (List.finRange m).all fun k => tripleOK a b p i j k

/-- The six directions `±e_r`. -/
def dirs : Fin 6 → ZV :=
  ![((1, 0), (0, 0), (0, 0)), ((-1, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0)),
    ((0, 0), (-1, 0), (0, 0)), ((0, 0), (0, 0), (1, 0)), ((0, 0), (0, 0), (-1, 0))]

/-- Exact check that three planes bound the solid in the direction `u`. -/
def boundOK (a : Fin m → ZV) (u : ZV) (t : Fin m × Fin m × Fin m) : Bool :=
  let i := t.1; let j := t.2.1; let k := t.2.2
  let D := zvDet (a i) (a j) (a k)
  zpPos (zpMul D D) &&
  zpNonneg (zpMul (zvDot u (zvCross (a j) (a k))) D) &&
  zpNonneg (zpMul (zvDot u (zvCross (a k) (a i))) D) &&
  zpNonneg (zpMul (zvDot u (zvCross (a i) (a j))) D)

/-- Exact check that the solid is bounded, with one triple of planes per direction. -/
def boundB (a : Fin m → ZV) (c : Fin 6 → Fin m × Fin m × Fin m) : Bool :=
  (List.finRange 6).all fun s => boundOK a (dirs s) (c s)

/-! ### Cramer's rule in `ℤ[φ]` -/

lemma ev_zvDet (u v w : ZV) : ev (zvDet u v w) =
    ev u.1 * (ev v.2.1 * ev w.2.2 - ev v.2.2 * ev w.2.1) + ev u.2.1 * (ev v.2.2 * ev w.1 - ev v.1 * ev w.2.2) +
    ev u.2.2 * (ev v.1 * ev w.2.1 - ev v.2.1 * ev w.1) := by
  simp only [zvDet, zvDot, zvCross, ev_add, ev_sub, ev_mul]

/-- `D x = Σ (n_t · x) c_t` for every `x`, with `c_i = n_j × n_k` and cyclically. -/
lemma cramer_vec (a : Fin m → ZV) (i j k : Fin m) (x : Fin 3 → ℝ) :
    ev (zvDet (a i) (a j) (a k)) • x =
      fLin (a i) x • evV (zvCross (a j) (a k)) + fLin (a j) x • evV (zvCross (a k) (a i)) +
        fLin (a k) x • evV (zvCross (a i) (a j)) := by
  rw [ev_zvDet]
  funext r
  fin_cases r <;> simp [evV, fLin, zvCross, ev_sub, ev_mul] <;> ring

lemma evV_cramerN (a : Fin m → ZV) (b : Fin m → ZP) (i j k : Fin m) :
    evV (cramerN a b i j k) = ev (b i) • evV (zvCross (a j) (a k)) + ev (b j) • evV (zvCross (a k) (a i)) +
      ev (b k) • evV (zvCross (a i) (a j)) := by
  simp only [cramerN, evV_add, evV_smul]

/-- At a point on three planes, `D x = N`. -/
lemma cramer_point {a : Fin m → ZV} {b : Fin m → ZP} {i j k : Fin m} {x : Fin 3 → ℝ}
    (hi : fLin (a i) x = ev (b i)) (hj : fLin (a j) x = ev (b j)) (hk : fLin (a k) x = ev (b k)) :
    ev (zvDet (a i) (a j) (a k)) • x = evV (cramerN a b i j k) := by
  rw [cramer_vec, evV_cramerN, hi, hj, hk]

/-! ### Extreme points have three independent active planes -/

/-- The unit vectors as `ℤ[φ]` vectors. -/
def eZ : Fin 3 → ZV := ![((1, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (1, 0))]

lemma triple_cyc (u v w : ZV) : ev (zvDot u (zvCross v w)) = ev (zvDot w (zvCross u v)) := by
  simp only [zvDot, zvCross, ev_add, ev_sub, ev_mul]; ring

lemma evV_eq_zero_iff (u : ZV) : evV u = 0 ↔ ev u.1 = 0 ∧ ev u.2.1 = 0 ∧ ev u.2.2 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [evV] using congrFun h 0, by simpa [evV] using congrFun h 1, by simpa [evV] using congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩
    funext r; fin_cases r <;> simp [evV, h0, h1, h2]

@[simp] lemma ev_zero' : ev ((0 : ℤ), (0 : ℤ)) = 0 := by simp [ev]
@[simp] lemma ev_one' : ev ((1 : ℤ), (0 : ℤ)) = 1 := by simp [ev]

/-- A nonzero normal has a nonzero cross product with one of the unit vectors. -/
lemma exists_cross_ne (u : ZV) (hu : evV u ≠ 0) : ∃ r, evV (zvCross u (eZ r)) ≠ 0 := by
  by_contra h
  push Not at h
  have h0 := (evV_eq_zero_iff _).1 (h 0)
  have h1 := (evV_eq_zero_iff _).1 (h 1)
  simp only [zvCross, eZ, ev_sub, ev_mul, ev_zero', ev_one', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, mul_zero, mul_one, sub_zero, zero_sub, neg_eq_zero] at h0 h1
  apply hu
  rw [evV_eq_zero_iff]
  exact ⟨h1.2.2, h0.2.2, h0.2.1⟩

/-- If no three active planes are independent, some nonzero direction is parallel to every active plane. -/
lemma exists_dir (a : Fin m → ZV) (A : Fin m → Prop)
    (h : ∀ i j k, A i → A j → A k → ev (zvDet (a i) (a j) (a k)) = 0) :
    ∃ d : Fin 3 → ℝ, d ≠ 0 ∧ ∀ k, A k → fLin (a k) d = 0 := by
  by_cases h1 : ∃ i j, A i ∧ A j ∧ evV (zvCross (a i) (a j)) ≠ 0
  · obtain ⟨i, j, hi, hj, hc⟩ := h1
    refine ⟨_, hc, fun k hk => ?_⟩
    rw [fLin_evV]
    exact h k i j hk hi hj
  push Not at h1
  by_cases h2 : ∃ i, A i ∧ evV (a i) ≠ 0
  · obtain ⟨i, hi, hn⟩ := h2
    obtain ⟨r, hr⟩ := exists_cross_ne (a i) hn
    refine ⟨_, hr, fun k hk => ?_⟩
    rw [fLin_evV, triple_cyc, ← fLin_evV, h1 k i hk hi, map_zero]
  push Not at h2
  refine ⟨evV (eZ 0), ?_, fun k hk => ?_⟩
  · intro h0; have := congrFun h0 0; simp [evV, eZ, ev] at this
  · have hz := (evV_eq_zero_iff _).1 (h2 k hk)
    simp [fLin, hz.1, hz.2.1, hz.2.2]

/-- **Extreme points.** Every extreme point of the solid lies on three face planes with nonzero determinant. -/
theorem extreme_active (a : Fin m → ZV) (b : Fin m → ZP) {x : Fin 3 → ℝ}
    (hx : x ∈ (faceSolid a b).extremePoints ℝ) :
    ∃ i j k, fLin (a i) x = ev (b i) ∧ fLin (a j) x = ev (b j) ∧ fLin (a k) x = ev (b k) ∧
      ev (zvDet (a i) (a j) (a k)) ≠ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨d, hd0, hd⟩ := exists_dir a (fun i => fLin (a i) x = ev (b i)) (fun i j k hi hj hk => hne i j k hi hj hk)
  have hmem := hx.1
  -- near `0`, both `x + ε d` and `x - ε d` satisfy every face inequality
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ l, fLin (a l) (x + ε • d) ≤ ev (b l) ∧ fLin (a l) (x - ε • d) ≤ ev (b l) := by
    rw [eventually_all]
    intro l
    by_cases hl : fLin (a l) x = ev (b l)
    · refine Eventually.of_forall fun ε => ?_
      simp [map_add, map_sub, map_smul, hd l hl, hl]
    · have hlt : fLin (a l) x < ev (b l) := lt_of_le_of_ne (hmem l) hl
      have c1 : Continuous fun ε : ℝ => fLin (a l) (x + ε • d) := by fun_prop
      have c2 : Continuous fun ε : ℝ => fLin (a l) (x - ε • d) := by fun_prop
      have h01 : (fun ε : ℝ => fLin (a l) (x + ε • d)) 0 < ev (b l) := by simpa using hlt
      have h02 : (fun ε : ℝ => fLin (a l) (x - ε • d)) 0 < ev (b l) := by simpa using hlt
      have e1 := (c1.tendsto 0).eventually (Iio_mem_nhds h01)
      have e2 := (c2.tendsto 0).eventually (Iio_mem_nhds h02)
      filter_upwards [e1, e2] with ε h1 h2 using ⟨le_of_lt h1, le_of_lt h2⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set ε := δ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hεb := hball (show dist ε 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; linarith)
  have hp : x + ε • d ∈ faceSolid a b := fun l => (hεb l).1
  have hm : x - ε • d ∈ faceSolid a b := fun l => (hεb l).2
  have hseg : x ∈ openSegment ℝ (x + ε • d) (x - ε • d) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have := hx.2 hp hm hseg
  have hd' : ε • d = 0 := by
    have h' : x + ε • d - x = 0 := by rw [this, sub_self]
    simpa using h'
  exact hd0 ((smul_eq_zero.1 hd').resolve_left hε.ne')

/-- With the triple check, every extreme point is a listed corner. -/
theorem extreme_corner {a : Fin m → ZV} {b : Fin m → ZP} {p : Fin n → ZV} (hT : triplesB a b p = true)
    {x : Fin 3 → ℝ} (hx : x ∈ (faceSolid a b).extremePoints ℝ) : x ∈ range fun q => evV (p q) := by
  obtain ⟨i, j, k, hi, hj, hk, hD⟩ := extreme_active a b hx
  have hc := cramer_point hi hj hk
  simp only [triplesB, List.all_eq_true, List.mem_finRange, forall_const] at hT
  have ht := hT i j k
  simp only [tripleOK, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and] at ht
  rcases ht with (h0 | ⟨l, hl⟩) | ⟨q, hq⟩
  · exact absurd (by rw [h0]; simp [ev]) hD
  · -- the meeting point lies strictly outside plane `l`: impossible for a point of the solid
    have hpos := ev_pos hl
    simp only [ev_mul, ev_sub] at hpos
    rw [← fLin_evV, ← hc, map_smul, smul_eq_mul] at hpos
    have hxl := hx.1 l
    have : (ev (zvDet (a i) (a j) (a k)) * fLin (a l) x - ev (b l) * ev (zvDet (a i) (a j) (a k))) *
        ev (zvDet (a i) (a j) (a k)) = ev (zvDet (a i) (a j) (a k)) ^ 2 * (fLin (a l) x - ev (b l)) := by ring
    rw [this] at hpos
    have : ev (zvDet (a i) (a j) (a k)) ^ 2 * (fLin (a l) x - ev (b l)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    linarith
  · refine ⟨q, ?_⟩
    have h1 : ev (zvDet (a i) (a j) (a k)) • evV (p q) = ev (zvDet (a i) (a j) (a k)) • x := by
      rw [hc, ← hq, evV_smul]
    exact smul_right_injective _ hD h1

/-! ### Bounded, compact, and the hull -/

lemma bound_dir {a : Fin m → ZV} {b : Fin m → ZP} {u : ZV} {t : Fin m × Fin m × Fin m} (h : boundOK a u t = true) :
    ∃ K : ℝ, ∀ x ∈ faceSolid a b, fLin u x ≤ K := by
  obtain ⟨i, j, k⟩ := t
  simp only [boundOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hD, hi⟩, hj⟩, hk⟩ := h
  have hD' := ev_pos hD; have hi' := ev_nonneg hi; have hj' := ev_nonneg hj; have hk' := ev_nonneg hk
  simp only [ev_mul] at hD' hi' hj' hk'
  set D := ev (zvDet (a i) (a j) (a k))
  refine ⟨(ev (b i) * (ev (zvDot u (zvCross (a j) (a k))) * D) + ev (b j) * (ev (zvDot u (zvCross (a k) (a i))) * D) +
    ev (b k) * (ev (zvDot u (zvCross (a i) (a j))) * D)) / (D * D), fun x hx => ?_⟩
  have hc := congrArg (fLin u) (cramer_vec a i j k x)
  simp only [map_add, map_smul, smul_eq_mul, fLin_evV] at hc
  rw [le_div_iff₀ hD']
  have e : fLin u x * (D * D) = (fLin (a i) x * (ev (zvDot u (zvCross (a j) (a k))) * D) +
      fLin (a j) x * (ev (zvDot u (zvCross (a k) (a i))) * D) + fLin (a k) x * (ev (zvDot u (zvCross (a i) (a j))) * D)) := by
    rw [show fLin u x * (D * D) = (D * fLin u x) * D by ring, hc]; ring
  rw [e]
  have := hx i; have := hx j; have := hx k
  gcongr <;> assumption

lemma dirs_pair (r : Fin 3) : ∃ s t : Fin 6, (∀ x : Fin 3 → ℝ, fLin (dirs s) x = x r) ∧
    (∀ x : Fin 3 → ℝ, fLin (dirs t) x = - x r) := by
  fin_cases r
  · exact ⟨0, 1, fun x => by simp [dirs, fLin], fun x => by simp [dirs, fLin, ev]⟩
  · exact ⟨2, 3, fun x => by simp [dirs, fLin], fun x => by simp [dirs, fLin, ev]⟩
  · exact ⟨4, 5, fun x => by simp [dirs, fLin], fun x => by simp [dirs, fLin, ev]⟩

theorem isBounded_faceSolid {a : Fin m → ZV} {b : Fin m → ZP} {c : Fin 6 → Fin m × Fin m × Fin m}
    (h : boundB a c = true) : Bornology.IsBounded (faceSolid a b) := by
  simp only [boundB, List.all_eq_true, List.mem_finRange, forall_const] at h
  choose K hK using fun s => bound_dir (b := b) (h s)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨∑ s, |K s|, fun x hx => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun r => ?_
  obtain ⟨s, t, hs, ht⟩ := dirs_pair r
  have h1 := hK s x hx; have h2 := hK t x hx
  rw [hs] at h1; rw [ht] at h2
  have s1 : |K s| ≤ ∑ s, |K s| := Finset.single_le_sum (fun s _ => abs_nonneg (K s)) (Finset.mem_univ _)
  have s2 : |K t| ≤ ∑ s, |K s| := Finset.single_le_sum (fun s _ => abs_nonneg (K s)) (Finset.mem_univ _)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [le_abs_self (K s), le_abs_self (K t)]

lemma isClosed_faceSolid (a : Fin m → ZV) (b : Fin m → ZP) : IsClosed (faceSolid a b) := by
  have : faceSolid a b = ⋂ i, {x | fLin (a i) x ≤ ev (b i)} := by ext x; simp [faceSolid]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (fLin (a i)).continuous_of_finiteDimensional continuous_const

/-- **Faces inside the hull.** -/
theorem faceSolid_subset_cornerSolid {a : Fin m → ZV} {b : Fin m → ZP} {p : Fin n → ZV}
    {c : Fin 6 → Fin m × Fin m × Fin m} (hT : triplesB a b p = true) (hB : boundB a c = true) :
    faceSolid a b ⊆ cornerSolid p := by
  have hK : IsCompact (faceSolid a b) := Metric.isCompact_of_isClosed_isBounded (isClosed_faceSolid a b)
    (isBounded_faceSolid (b := b) hB)
  rw [← closure_convexHull_extremePoints hK (convex_faceSolid a b)]
  have hfin : (range fun q => evV (p q)).Finite := finite_range _
  calc closure (convexHull ℝ ((faceSolid a b).extremePoints ℝ))
      ⊆ closure (convexHull ℝ (range fun q => evV (p q))) :=
        closure_mono (convexHull_mono fun x hx => extreme_corner hT hx)
    _ = cornerSolid p := (hfin.isClosed_convexHull ℝ).closure_eq

/-- **Two descriptions of one solid.** -/
theorem faceSolid_eq_cornerSolid {a : Fin m → ZV} {b : Fin m → ZP} {p : Fin n → ZV}
    {c : Fin 6 → Fin m × Fin m × Fin m} (hin : insideB a b p = true) (hT : triplesB a b p = true)
    (hB : boundB a c = true) : faceSolid a b = cornerSolid p :=
  (faceSolid_subset_cornerSolid hT hB).antisymm (cornerSolid_subset_faceSolid hin)

end DictoNesting

/-! ### Witness certificates for large solids (roadmap L1, step c)

For solids with many faces the generator supplies, for each triple `i < j < k` (in lexicographic order), a code: `0` for
a zero determinant, `1 + l` for a plane `l` that the meeting point lies strictly outside, `1 + m + q` for the corner `q` it
equals. The kernel checks one fact per triple. -/

namespace DictoNesting

open DictoHeptahedraProof Set

variable {m n : ℕ}

/-- The triples `i < j < k`, in lexicographic order. -/
def triList (m : ℕ) : List (Fin m × Fin m × Fin m) :=
  (List.finRange m).flatMap fun i => (List.finRange m).flatMap fun j =>
    (List.finRange m).filterMap fun k => if i < j ∧ j < k then some (i, j, k) else none

lemma mem_triList {i j k : Fin m} (hij : i < j) (hjk : j < k) : (i, j, k) ∈ triList m := by
  simp only [triList, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
  exact ⟨i, j, k, by simp [hij, hjk]⟩

/-- One witness check. -/
def witnessOK (a : Fin m → ZV) (b : Fin m → ZP) (p : Fin n → ZV) (t : Fin m × Fin m × Fin m) (c : ℕ) : Bool :=
  let D := zvDet (a t.1) (a t.2.1) (a t.2.2)
  let N := cramerN a b t.1 t.2.1 t.2.2
  if c = 0 then decide (D = (0, 0))
  else if h : c - 1 < m then zpPos (zpMul (zpSub (zvDot (a ⟨c - 1, h⟩) N) (zpMul (b ⟨c - 1, h⟩) D)) D)
  else if h' : c - 1 - m < n then decide (zvSmul D (p ⟨c - 1 - m, h'⟩) = N)
  else false

/-- The whole witness certificate. -/
def witnessB (a : Fin m → ZV) (b : Fin m → ZP) (p : Fin n → ZV) (w : List ℕ) : Bool :=
  decide (w.length = (triList m).length) && ((triList m).zip w).all fun x => witnessOK a b p x.1 x.2

lemma witnessOK_tripleOK {a : Fin m → ZV} {b : Fin m → ZP} {p : Fin n → ZV} {t : Fin m × Fin m × Fin m} {c : ℕ}
    (h : witnessOK a b p t c = true) : tripleOK a b p t.1 t.2.1 t.2.2 = true := by
  unfold witnessOK at h
  simp only [tripleOK, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and]
  split_ifs at h with h0 h1 h2
  · exact Or.inl (Or.inl (by simpa using h))
  · exact Or.inl (Or.inr ⟨_, h⟩)
  · exact Or.inr ⟨_, by simpa using h⟩

lemma witnessB_triple {a : Fin m → ZV} {b : Fin m → ZP} {p : Fin n → ZV} {w : List ℕ} (hW : witnessB a b p w = true)
    {i j k : Fin m} (hij : i < j) (hjk : j < k) : tripleOK a b p i j k = true := by
  simp only [witnessB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hW
  obtain ⟨hlen, hall⟩ := hW
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (mem_triList hij hjk)
  have hidx' : idx < w.length := hlen ▸ hidx
  have hz : ((triList m)[idx], w[idx]) ∈ (triList m).zip w := by
    have := List.getElem_mem (l := (triList m).zip w) (n := idx) (by simp [hidx, hidx'])
    simpa [List.getElem_zip] using this
  have := witnessOK_tripleOK (hall _ hz)
  simpa [hget] using this

/-- Determinant under the six orders of three planes. -/
lemma ev_zvDet_swap12 (u v w : ZV) : ev (zvDet v u w) = - ev (zvDet u v w) := by rw [ev_zvDet, ev_zvDet]; ring
lemma ev_zvDet_swap23 (u v w : ZV) : ev (zvDet u w v) = - ev (zvDet u v w) := by rw [ev_zvDet, ev_zvDet]; ring
lemma ev_zvDet_swap13 (u v w : ZV) : ev (zvDet w v u) = - ev (zvDet u v w) := by rw [ev_zvDet, ev_zvDet]; ring

/-- An independent active triple can be put in increasing order. -/
lemma sorted_triple {a : Fin m → ZV} {A : Fin m → Prop} {i j k : Fin m} (hi : A i) (hj : A j) (hk : A k)
    (hD : ev (zvDet (a i) (a j) (a k)) ≠ 0) :
    ∃ i' j' k', i' < j' ∧ j' < k' ∧ A i' ∧ A j' ∧ A k' ∧ ev (zvDet (a i') (a j') (a k')) ≠ 0 := by
  have hne : ∀ u v w : ZV, ev (zvDet u v w) ≠ 0 → ev (zvDet v u w) ≠ 0 ∧ ev (zvDet u w v) ≠ 0 ∧ ev (zvDet w v u) ≠ 0 :=
    fun u v w h => ⟨by rw [ev_zvDet_swap12]; exact neg_ne_zero.2 h, by rw [ev_zvDet_swap23]; exact neg_ne_zero.2 h,
      by rw [ev_zvDet_swap13]; exact neg_ne_zero.2 h⟩
  have hdist : i ≠ j ∧ j ≠ k ∧ i ≠ k := by
    refine ⟨fun e => hD ?_, fun e => hD ?_, fun e => hD ?_⟩ <;> subst e <;> rw [ev_zvDet] <;> ring
  obtain ⟨h1, h2, h3⟩ := hdist
  rcases lt_or_gt_of_ne h1 with hij | hij <;> rcases lt_or_gt_of_ne h2 with hjk | hjk <;>
    rcases lt_or_gt_of_ne h3 with hik | hik
  all_goals first
    | exact ⟨i, j, k, hij, hjk, hi, hj, hk, hD⟩
    | exact ⟨i, k, j, hik, hjk, hi, hk, hj, (hne _ _ _ hD).2.1⟩
    | exact ⟨j, i, k, hij, hik, hj, hi, hk, (hne _ _ _ hD).1⟩
    | exact ⟨k, j, i, hjk, hij, hk, hj, hi, (hne _ _ _ hD).2.2⟩
    | exact ⟨j, k, i, hjk, hik, hj, hk, hi, by
        have := (hne _ _ _ (hne _ _ _ hD).1).2.1; rw [ev_zvDet] at this ⊢; intro h0; apply this; linarith⟩
    | exact ⟨k, i, j, hik, hij, hk, hi, hj, by
        have := (hne _ _ _ (hne _ _ _ hD).2.1).1; rw [ev_zvDet] at this ⊢; intro h0; apply this; linarith⟩
    | exact absurd (hij.trans hjk) (not_lt.2 hik.le)
    | exact absurd (hjk.trans hij) (not_lt.2 hik.le)
    | omega

/-- With the witness certificate, every extreme point is a listed corner. -/
theorem extreme_corner_w {a : Fin m → ZV} {b : Fin m → ZP} {p : Fin n → ZV} {w : List ℕ} (hW : witnessB a b p w = true)
    {x : Fin 3 → ℝ} (hx : x ∈ (faceSolid a b).extremePoints ℝ) : x ∈ range fun q => evV (p q) := by
  obtain ⟨i, j, k, hi, hj, hk, hD⟩ := extreme_active a b hx
  obtain ⟨i', j', k', hij, hjk, hi', hj', hk', hD'⟩ :=
    sorted_triple (A := fun l => fLin (a l) x = ev (b l)) hi hj hk hD
  have hT := witnessB_triple hW hij hjk
  -- reuse the single-triple argument of `extreme_corner`
  have hc := cramer_point hi' hj' hk'
  simp only [tripleOK, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and] at hT
  rcases hT with (h0 | ⟨l, hl⟩) | ⟨q, hq⟩
  · exact absurd (by rw [h0]; simp [ev]) hD'
  · have hpos := ev_pos hl
    simp only [ev_mul, ev_sub] at hpos
    rw [← fLin_evV, ← hc, map_smul, smul_eq_mul] at hpos
    have hxl := hx.1 l
    have e : (ev (zvDet (a i') (a j') (a k')) * fLin (a l) x - ev (b l) * ev (zvDet (a i') (a j') (a k'))) *
        ev (zvDet (a i') (a j') (a k')) = ev (zvDet (a i') (a j') (a k')) ^ 2 * (fLin (a l) x - ev (b l)) := by ring
    rw [e] at hpos
    have : ev (zvDet (a i') (a j') (a k')) ^ 2 * (fLin (a l) x - ev (b l)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    linarith
  · refine ⟨q, ?_⟩
    have h1 : ev (zvDet (a i') (a j') (a k')) • evV (p q) = ev (zvDet (a i') (a j') (a k')) • x := by
      rw [hc, ← hq, evV_smul]
    exact smul_right_injective _ hD' h1

/-- **Two descriptions of one solid**, with the witness certificate. -/
theorem faceSolid_eq_cornerSolid_w {a : Fin m → ZV} {b : Fin m → ZP} {p : Fin n → ZV}
    {c : Fin 6 → Fin m × Fin m × Fin m} {w : List ℕ} (hin : insideB a b p = true) (hW : witnessB a b p w = true)
    (hB : boundB a c = true) : faceSolid a b = cornerSolid p := by
  refine Set.Subset.antisymm ?_ (cornerSolid_subset_faceSolid hin)
  have hK : IsCompact (faceSolid a b) := Metric.isCompact_of_isClosed_isBounded (isClosed_faceSolid a b)
    (isBounded_faceSolid (b := b) hB)
  rw [← closure_convexHull_extremePoints hK (convex_faceSolid a b)]
  have hfin : (range fun q => evV (p q)).Finite := finite_range _
  calc closure (convexHull ℝ ((faceSolid a b).extremePoints ℝ))
      ⊆ closure (convexHull ℝ (range fun q => evV (p q))) :=
        closure_mono (convexHull_mono fun x hx => extreme_corner_w hW hx)
    _ = cornerSolid p := (hfin.isClosed_convexHull ℝ).closure_eq

end DictoNesting

namespace DictoNesting

/-- Codes packed `k` per chunk in base `B`, unpacked by the kernel (soundness does not depend on the packing). -/
def unpackChunk (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => x % B :: unpackChunk B k (x / B)

def unpack (B k : ℕ) (chunks : List ℕ) : List ℕ := chunks.flatMap (unpackChunk B k)

end DictoNesting

/-! ### Row certificates: one small kernel check per first plane (memory stays bounded)

The single witness list of a large solid made one kernel check of up to `10⁵` triples, too large in memory. Here the
triples `i < j < k` are grouped by `i`; each row is its own theorem in the generated file, and `extreme_corner_of_rows`
joins them. -/

namespace DictoNesting

open DictoHeptahedraProof Set

variable {m n : ℕ}

/-- The triples `(i, j, k)` with `i < j < k`, for one `i`. -/
def rowList (m : ℕ) (i : Fin m) : List (Fin m × Fin m × Fin m) :=
  (List.finRange m).flatMap fun j => (List.finRange m).filterMap fun k => if i < j ∧ j < k then some (i, j, k) else none

lemma mem_rowList {i j k : Fin m} (hij : i < j) (hjk : j < k) : (i, j, k) ∈ rowList m i := by
  simp only [rowList, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
  exact ⟨j, k, by simp [hij, hjk]⟩

/-- The witness check of one row. -/
def rowB (a : Fin m → ZV) (b : Fin m → ZP) (p : Fin n → ZV) (i : Fin m) (w : List ℕ) : Bool :=
  decide (w.length = (rowList m i).length) && ((rowList m i).zip w).all fun x => witnessOK a b p x.1 x.2

lemma rowB_triple {a : Fin m → ZV} {b : Fin m → ZP} {p : Fin n → ZV} {i : Fin m} {w : List ℕ}
    (hW : rowB a b p i w = true) {j k : Fin m} (hij : i < j) (hjk : j < k) : tripleOK a b p i j k = true := by
  simp only [rowB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hW
  obtain ⟨hlen, hall⟩ := hW
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (mem_rowList hij hjk)
  have hidx' : idx < w.length := hlen ▸ hidx
  have hz : ((rowList m i)[idx], w[idx]) ∈ (rowList m i).zip w := by
    have := List.getElem_mem (l := (rowList m i).zip w) (n := idx) (by simp [hidx, hidx'])
    simpa [List.getElem_zip] using this
  have := witnessOK_tripleOK (hall _ hz)
  simpa [hget] using this

/-- Every extreme point is a listed corner, from the checks of the ordered triples. -/
theorem extreme_corner_of {a : Fin m → ZV} {b : Fin m → ZP} {p : Fin n → ZV}
    (hT : ∀ i j k : Fin m, i < j → j < k → tripleOK a b p i j k = true)
    {x : Fin 3 → ℝ} (hx : x ∈ (faceSolid a b).extremePoints ℝ) : x ∈ range fun q => evV (p q) := by
  obtain ⟨i, j, k, hi, hj, hk, hD⟩ := extreme_active a b hx
  obtain ⟨i', j', k', hij, hjk, hi', hj', hk', hD'⟩ :=
    sorted_triple (A := fun l => fLin (a l) x = ev (b l)) hi hj hk hD
  have hT' := hT i' j' k' hij hjk
  have hc := cramer_point hi' hj' hk'
  simp only [tripleOK, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and] at hT'
  rcases hT' with (h0 | ⟨l, hl⟩) | ⟨q, hq⟩
  · exact absurd (by rw [h0]; simp [ev]) hD'
  · have hpos := ev_pos hl
    simp only [ev_mul, ev_sub] at hpos
    rw [← fLin_evV, ← hc, map_smul, smul_eq_mul] at hpos
    have hxl := hx.1 l
    have e : (ev (zvDet (a i') (a j') (a k')) * fLin (a l) x - ev (b l) * ev (zvDet (a i') (a j') (a k'))) *
        ev (zvDet (a i') (a j') (a k')) = ev (zvDet (a i') (a j') (a k')) ^ 2 * (fLin (a l) x - ev (b l)) := by ring
    rw [e] at hpos
    have : ev (zvDet (a i') (a j') (a k')) ^ 2 * (fLin (a l) x - ev (b l)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    linarith
  · refine ⟨q, ?_⟩
    have h1 : ev (zvDet (a i') (a j') (a k')) • evV (p q) = ev (zvDet (a i') (a j') (a k')) • x := by
      rw [hc, ← hq, evV_smul]
    exact smul_right_injective _ hD' h1

/-- **Two descriptions of one solid**, from row certificates. -/
theorem faceSolid_eq_cornerSolid_rows {a : Fin m → ZV} {b : Fin m → ZP} {p : Fin n → ZV}
    {c : Fin 6 → Fin m × Fin m × Fin m} {W : Fin m → List ℕ} (hin : insideB a b p = true)
    (hW : ∀ i, rowB a b p i (W i) = true) (hB : boundB a c = true) : faceSolid a b = cornerSolid p := by
  refine Set.Subset.antisymm ?_ (cornerSolid_subset_faceSolid hin)
  have hK : IsCompact (faceSolid a b) := Metric.isCompact_of_isClosed_isBounded (isClosed_faceSolid a b)
    (isBounded_faceSolid (b := b) hB)
  rw [← closure_convexHull_extremePoints hK (convex_faceSolid a b)]
  have hfin : (range fun q => evV (p q)).Finite := finite_range _
  calc closure (convexHull ℝ ((faceSolid a b).extremePoints ℝ))
      ⊆ closure (convexHull ℝ (range fun q => evV (p q))) :=
        closure_mono (convexHull_mono fun x hx =>
          extreme_corner_of (fun i j k hij hjk => rowB_triple (hW i) hij hjk) hx)
    _ = cornerSolid p := (hfin.isClosed_convexHull ℝ).closure_eq

end DictoNesting
