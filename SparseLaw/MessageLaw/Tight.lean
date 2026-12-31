module

public import SparseLaw.Flow.DuplicateBound
public import SparseLaw.Flow.ContinuousTrial
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Uniform tightness of positive-width stationary messages

Subtract the log of the smallest complement from every slope in a row.
This preserves comparison and bounds the normalized slopes between log
mass and zero, including near corners. Three large marks then force the
normalized diagonal slope to be very negative. -/
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.MessageLaw
open Flow Stationary Stationary.Tree Slightly

private def scale (x : Tri) := min (1-x.1) (min (1-x.2) (1-rest x))

private lemma normalized {p m : ℝ} (hp : 0 < p) (hm : 0 < m) (h : m ≤ 1-p)
    (k : p*(1-p) ≤ m) :
    -1 ≤ p*(slope p - log m) ∧ slope p - log m ≤ 0 := by
  have a : 0 < 1-p := hm.trans_le h
  have b := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at b
  have c : -1 ≤ p*log p := by
    nlinarith [mul_le_mul_of_nonneg_left b hp.le, mul_inv_cancel₀ hp.ne']
  unfold Slightly.slope
  refine ⟨c.trans (mul_le_mul_of_nonneg_left ?_ hp.le), sub_nonpos.mpr (log_le_log (mul_pos hp a) k)⟩
  rw [log_mul hp.ne' a.ne']
  linarith [log_le_log hm h]

private lemma bounds {x : Tri} (h : Inside x) :
    0 < scale x ∧
    (-1 ≤ x.1*(slope x.1-log (scale x)) ∧ slope x.1-log (scale x) ≤ 0) ∧
    (-1 ≤ x.2*(slope x.2-log (scale x)) ∧ slope x.2-log (scale x) ≤ 0) ∧
    (-1 ≤ rest x*(slope (rest x)-log (scale x)) ∧ slope (rest x)-log (scale x) ≤ 0) := by
  obtain ⟨a,b,c⟩ := h
  have s := Inside.sum x
  have m : 0 < scale x := by unfold scale; simp only [lt_min_iff]; exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨m,normalized a m (min_le_left _ _) ?_,
    normalized b m ((min_le_right _ _).trans (min_le_left _ _)) ?_,
    normalized c m ((min_le_right _ _).trans (min_le_right _ _)) ?_⟩
  all_goals unfold scale; simp only [le_min_iff]; constructor <;> [skip; constructor] <;> nlinarith

private lemma row_entropy {x z : Tri} (hx : Inside x) (hz : Inside z) :
    -6 - z.1*(slope x.1-log (scale x)) ≤ triCost x z := by
  obtain ⟨_,a,b,c⟩ := bounds hx
  obtain ⟨_,i,j,k⟩ := bounds hz
  have e : (x.1+x.2+rest x-(z.1+z.2+rest z))*(log (scale x)-log (scale z)) = 0 := by
    rw [Inside.sum, Inside.sum, sub_self, zero_mul]
  unfold triCost gradCost
  linarith only [e,a.1,b.1,c.1,i.1,j.1,k.1,
    mul_nonpos_of_nonneg_of_nonpos hx.1.le i.2,
    mul_nonpos_of_nonneg_of_nonpos hx.2.1.le j.2,
    mul_nonpos_of_nonneg_of_nonpos hx.2.2.le k.2,
    mul_nonpos_of_nonneg_of_nonpos hz.2.1.le b.2,
    mul_nonpos_of_nonneg_of_nonpos hz.2.2.le c.2]

private lemma force_cost {x z : Tri} {b L : ℝ} (hx : Inside x) (hz : Inside z)
    (hl : 0 < L) (h : b ≤ z.1)
    (a : exp L*x.1 ≤ x.2) (c : exp L*x.1 ≤ rest x) :
    b*L-6 ≤ triCost x z := by
  have s := Inside.sum x
  have m : exp L*x.1 ≤ scale x := by
    unfold scale
    exact le_min (by linarith [hx.2.2]) (le_min (by linarith [hx.1]) (by linarith [hx.1]))
  have p := hx.1
  have t : 0 < 1-x.1 := by linarith [hx.2.1,hx.2.2]
  have r := log_le_log (mul_pos (exp_pos L) (mul_pos p t))
    (show exp L*(x.1*(1-x.1)) ≤ scale x from le_trans
      (mul_le_mul_of_nonneg_left (by nlinarith : x.1*(1-x.1) ≤ x.1) (exp_pos L).le) m)
  rw [log_mul (exp_pos L).ne' (mul_pos p t).ne',log_exp] at r
  have k : L ≤ -(slope x.1-log (scale x)) := by unfold Slightly.slope; linarith
  linarith only [row_entropy hx hz,mul_le_mul h k hl.le hz.1.le]

variable {d : ℝ≥0} {q t η B U L u : ℝ} {x y : Env → ℝ}

private lemma large_ratios (S : Solution d q η x) (he : 0 < η) (hq : q ≤ u)
    (hB : (d:ℝ) ≤ B) (hL : exp L*u*d ≤ B) :
    ∀ᵐ w ∂roots d, w.1.1 = 2 → w.2.1 = 1 → B < x (w.2.2 0) →
      B < x (w.1.2 0) → B < x (w.1.2 1) →
      exp L*(point d q η x w).1 ≤ (point d q η x w).2 ∧
      exp L*(point d q η x w).1 ≤ rest (point d q η x w) := by
  have hd := S.hd
  have pq := S.hq
  filter_upwards [S.cavity,S.budget,S.inputs_ge,S.full_pos he] with w A H ⟨i,j⟩ F n m a b c
  have V : 1 ≤ input d η x w.2 := by
    simp only [input,m,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
    exact le_add_of_nonneg_of_le he.le ((one_le_div hd).mpr (hB.trans a.le))
  have P := add_pos pq (mul_pos (he.trans_le i) (he.trans_le j))
  have R (k : ℕ) (hk : k ∈ Finset.range w.1.1) (h : B < x (w.1.2 k)) :
      exp L*diag d q η x w ≤ occ d x (cut w k) := by
    rw [(A k hk).2,le_div_iff₀ hd,diag,full,← mul_div_assoc,div_mul_eq_mul_div,
      div_mul_eq_mul_div,div_le_div_iff_of_pos_right P]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (exp_pos L).le) hd.le).trans
      ((hL.trans h.le).trans (le_mul_of_one_le_left (hd.le.trans (hB.trans h.le)) V))
  have r := R 1 (by simp [n]) c
  simp only [incident,n,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add] at H
  refine ⟨R 0 (by simp [n]) b,?_⟩
  simp only [rest,point]
  linarith [mul_pos he F]

private def floorMass (d : ℝ≥0) (t U : ℝ) := t / (t+(1+(U+U)/d)*(1+U/d))

private lemma trial_diag (S : Solution d t η y) (he : 0 < η) (he' : η ≤ 1) (hu : 0 < U) :
    ∀ᵐ w ∂roots d, w.1.1 = 2 → w.2.1 = 1 → y (w.2.2 0) ≤ U →
      y (w.1.2 0) ≤ U → y (w.1.2 1) ≤ U →
      floorMass d t U ≤ (point d t η y w).1 := by
  have hd := S.hd
  have ht := S.hq
  filter_upwards [S.inputs_ge] with w ⟨i,j⟩ n m a b c
  have H : input d η y w.1 ≤ 1+(U+U)/d := by
    simp only [input,n,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
    exact add_le_add he' (div_le_div_of_nonneg_right (add_le_add b c) hd.le)
  have G : input d η y w.2 ≤ 1+U/d := by
    simp only [input,m,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
    exact add_le_add he' (div_le_div_of_nonneg_right a hd.le)
  exact div_le_div₀ ht.le le_rfl (add_pos ht (mul_pos (he.trans_le i) (he.trans_le j)))
    (add_le_add_right (mul_le_mul H G (he.le.trans j) (by positivity)) t)

private def mass (d : ℝ≥0) (p : ℝ) :=
  (poissonMeasure d).real {1} * ((poissonMeasure d).real {2} * (p*p)^2)

private lemma mass_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : mass d a ≤ mass d b := by
  unfold mass
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg ha ha) (mul_self_le_mul_self ha h) 2)
    measureReal_nonneg) measureReal_nonneg

private lemma event_mean {s : Set Env} (ms : MeasurableSet s) {C : ℝ} (hc : 0 < C)
    {f : Star → ℝ} (i : Integrable f (roots d))
    (h : ∀ᵐ w ∂roots d, 0 ≤ f w ∧ (w ∈ twice (s ×ˢ s) → C ≤ f w)) :
    C * mass d ((poisson d).real s) ≤ ∫ w, f w ∂roots d := by
  have m := ms.prod ms
  have P := twice_lower m d
  unfold edges at P
  rw [measureReal_prod_prod] at P
  refine (mul_le_mul_of_nonneg_left P hc.le).trans ?_
  rw [← integral_indicator_one (twice_meas m), ← integral_const_mul]
  refine integral_mono_ae (((integrable_const (1 : ℝ)).indicator (twice_meas m)).const_mul C) i ?_
  filter_upwards [h] with w H
  by_cases hw : w ∈ twice (s ×ˢ s)
  · rw [indicator_of_mem hw,Pi.one_apply,mul_one]
    exact H.2 hw
  rw [indicator_of_notMem hw,mul_zero]
  exact H.1

private lemma star_bound (hd : 0 < (d:ℝ)) (pq : 0 < q) (hq : q ≤ u) (ht : 0 < t)
    (he : 0 < η) (he' : η ≤ 1) (hu : 0 < U) (hL : 0 < L)
    (hB : (d:ℝ) ≤ B) (hR : exp L*u*d ≤ B) (hc : 0 < floorMass d t U*L-6) :
    (floorMass d t U*L-6) * mass d ((poisson d).real
      {w | B < stationary d q η w ∧ stationary d t η w ≤ U}) ≤ |log q-log t| := by
  let s := {w | B < stationary d q η w ∧ stationary d t η w ≤ U}
  have A := stationary_solution hd pq he
  have T := stationary_solution hd ht he
  have ms : MeasurableSet s := (measurableSet_lt measurable_const A.meas).inter
    (measurableSet_le T.meas measurable_const)
  obtain ⟨i,I⟩ := comparison_mean A T (log_int hd pq he) (log_int hd ht he)
  refine (event_mean ms hc i ?_).trans I
  filter_upwards [comparison_lower A T he,large_ratios A he hq hB hR,trial_diag T he he' hu]
    with w H R D
  refine ⟨H.1,?_⟩
  rintro ⟨n,k,⟨a,b⟩,_,c⟩
  obtain ⟨X,Z,C⟩ := H.2 n
  obtain ⟨r,v⟩ := R n k a.1 b.1 c.1
  exact (force_cost X Z hL (D n k a.2 b.2 c.2) r v).trans C

private lemma tail_cover {s : Set Env} {K : ℝ} (h : ∀ᵐ w ∂poisson d, w ∉ s →
    y w ∈ Icc L U ∨ x w ≤ η*K) (hk : η*K ≤ B) :
    (poisson d).real {w | B < x w} ≤
      (poisson d).real s + (poisson d).real {w | B < x w ∧ y w ≤ U} := by
  refine le_trans ?_ (measureReal_union_le _ _)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with w H
  intro hw
  by_cases a : w ∈ s
  · exact Or.inl a
  exact Or.inr ⟨hw, ((H a).resolve_right fun e => (not_lt.mpr (e.trans hk)) hw).2⟩

/-- Uniform upper tightness on every compact positive price interval. -/
theorem tight (hd : 1 < (d:ℝ)) {l u : ℝ} (hl : 0 < l) (hu : 0 < u)
    {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Set.Icc l u,
      (poisson d).real {w | B < stationary d q η w} ≤ ε := by
  have pd := zero_lt_one.trans hd
  have hp : 0 < ε/2 := by positivity
  obtain ⟨t,b,U,K,ht,_,hU,hK,H⟩ := trial hd hl hp
  let M := |log l| + |log u| + |log t|
  have hm : 0 ≤ M := by unfold M; positivity
  have ha : 0 < mass d (ε/2) :=
    mul_pos (degree_mass_pos pd 1) (mul_pos (degree_mass_pos pd 2) (by positivity))
  have hf : 0 < floorMass d t U := by unfold floorMass; positivity
  obtain ⟨L,hL⟩ := exists_gt ((M / mass d (ε/2) + 6) / floorMass d t U)
  have pL : 0 < L := lt_trans (by positivity) hL
  have big : M / mass d (ε/2) < floorMass d t U*L-6 := by
    linarith only [(div_lt_iff₀ hf).mp hL]
  have hc := (div_nonneg hm ha.le).trans_lt big
  let B := max (max (d:ℝ) K) (exp L*u*d)
  have hB : (d:ℝ) ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hK' : K ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨B,lt_max_of_lt_right (mul_pos (mul_pos (exp_pos L) hu) pd),?_⟩
  filter_upwards [H,self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))] with η ⟨s,_,hs,F⟩ (e : 0 < η) e' q hq
  have pq := hl.trans_le hq.1
  have price : |log q-log t| ≤ M := by
    unfold M
    rw [abs_le]
    constructor <;> linarith [log_le_log hl hq.1,log_le_log pq hq.2,
      le_abs_self (log u),neg_le_abs (log l),abs_nonneg (log l),abs_nonneg (log u),
      le_abs_self (log t),neg_le_abs (log t)]
  have cost := star_bound pd pq hq.2 ht e e'.le hU pL hB (le_max_right _ _) hc
  have small : (poisson d).real {w | B < stationary d q η w ∧ stationary d t η w ≤ U} < ε/2 := by
    by_contra! g
    exact (not_le.mpr ((div_lt_iff₀ ha).mp big))
      ((mul_le_mul_of_nonneg_left (mass_mono hp.le g) hc.le).trans (cost.trans price))
  exact (tail_cover (F q hq.1) ((mul_le_of_le_one_left hK.le e'.le).trans hK')).trans
    (by linarith only [hs,small])

end SparseLaw.MessageLaw
