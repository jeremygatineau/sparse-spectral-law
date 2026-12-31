module

public import SparseLaw.Tree.PoissonLaw
public import TreeSpace

@[expose] public section


/-! # Survival on both sides of the Poisson tree

In the two-sided Poisson(d) tree a walk away from the root leaves along one of the two sides and then always follows
children on the side `true` (the side `false` of a child leads against the direction of the walk). `Alive τ k w` says
that such a walk of k steps starts at the word w, and `Side τ b k` that one of k + 1 steps leaves the root on the side b.

The number of children is Poisson and their subtrees are independent. So s₀ = 1 and s_{k+1} = 1 - exp(-d s_k) for the
probability s_k of a walk of k steps, on either side (`side_prob`), and the two sides are independent (`both_prob`).
s_k decreases to the positive solution s of s = 1 - exp(-d s) (`survival_tendsto`). -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open SpectralEdge SpectralEdge.TreeSpace
namespace SparseLaw.Agenda

variable {d : ℝ} {k : ℕ}

/-- A walk of k steps along the children of side `true` starts at w. -/
def Alive (τ : Ω) : ℕ → List Letter → Prop
  | 0, _ => True
  | k+1, w => ∃ j < τ (w, true), Alive τ k (w ++ [(true, j)])

/-- A walk of k + 1 steps leaves the root on the side b. -/
def Side (τ : Ω) (b : Bool) (k : ℕ) : Prop := ∃ j < τ ([], b), Alive τ k [(b, j)]

lemma alive_branch (τ : Ω) (a : Letter) (w : List Letter) : Alive τ k (a :: w) ↔ Alive (branch a τ) k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp only [Alive, List.cons_append, ih]; rfl

lemma alive_meas (k : ℕ) (w : List Letter) : MeasurableSet {τ | Alive τ k w} := by
  induction k generalizing w with
  | zero => exact MeasurableSet.univ
  | succ k ih =>
    have e : {τ | Alive τ (k+1) w} = ⋃ j : ℕ, {τ : Ω | j < τ (w, true)} ∩ {τ | Alive τ k (w ++ [(true, j)])} := by
      ext τ; simp [Alive]
    rw [e]
    exact .iUnion fun j => (measurableSet_lt measurable_const (measurable_pi_apply _)).inter (ih _)

/-- No child on one side starts a walk of k steps, as a set of pairs of a count and a sequence of subtrees. -/
def dead (k : ℕ) : Set (ℕ × (ℕ → Ω)) := {z | ∀ j < z.1, ¬ Alive (z.2 j) k []}

lemma dead_meas (k : ℕ) : MeasurableSet (dead k) := by
  have e : dead k = ⋂ j : ℕ, {z | j < z.1}ᶜ ∪ (fun z => z.2 j) ⁻¹' {τ | Alive τ k []}ᶜ := by
    ext z; simp [dead, imp_iff_not_or]
  rw [e]
  exact .iInter fun j => (measurableSet_lt measurable_const measurable_fst).compl.union
    ((alive_meas k []).compl.preimage (by fun_prop))

lemma side_iff (τ : Ω) (b : Bool) : Side τ b k ↔ side b τ ∉ dead k := by
  simp [Side, dead, side, count, alive_branch]

lemma side_measurable (b : Bool) (k : ℕ) : MeasurableSet {τ | Side τ b k} := by
  have e : {τ | Side τ b k} = side b ⁻¹' (dead k)ᶜ := Set.ext fun τ => side_iff τ b
  rw [e]; exact side_meas b (dead_meas k).compl

/-- The survival probability of k steps. -/
def survival (d : ℝ) (k : ℕ) : ℝ := (law d).real {τ | Alive τ k []}

/-- **One step of the branching process**, on either side. -/
lemma side_prob (hd : 0 ≤ d) (b : Bool) (k : ℕ) :
    (law d).real {τ | Side τ b k} = 1 - Real.exp (-(d*survival d k)) := by
  set D : Set Ω := {τ | Alive τ k []}ᶜ
  have mD : MeasurableSet D := (alive_meas k []).compl
  have hD : (law d).real D = 1 - survival d k := probReal_compl_eq_one_sub (alive_meas k [])
  have e : {τ | Side τ b k} = (side b ⁻¹' dead k)ᶜ := Set.ext fun τ => side_iff τ b
  rw [e, probReal_compl_eq_one_sub (side_meas b (dead_meas k))]
  congr 1
  rw [← map_measureReal_apply (side_meas b) (dead_meas k), side_map, measureReal_def,
    Measure.prod_apply (dead_meas k), lintegral_countable']
  have f (n : ℕ) : Measure.infinitePi (fun _ : ℕ => law d) (Prod.mk n ⁻¹' dead k) = law d D ^ n := by
    have := Measure.infinitePi_pi (fun _ : ℕ => law d) (s := Finset.range n) (t := fun _ => D) fun _ _ => mD
    rw [Finset.prod_const, Finset.card_range] at this
    rw [← this]
    congr 1
    ext y; simp [dead, D]
  have g (n : ℕ) : law d D ^ n * poissonMeasure d.toNNReal {n} =
      ENNReal.ofReal (Real.exp (-d)*((d*(1-survival d k))^n/n.factorial)) := by
    rw [poissonMeasure_singleton_eq, ← ENNReal.ofReal_toReal (measure_ne_top (law d) D), ← measureReal_def, hD,
      ← ENNReal.ofReal_pow (hD ▸ measureReal_nonneg), ← ENNReal.ofReal_mul (by rw [← hD]; positivity), poissonWeight,
      Real.coe_toNNReal d hd]
    congr 1; rw [mul_pow]; ring
  simp only [f, g]
  have s := (NormedSpace.expSeries_div_hasSum_exp (d*(1-survival d k))).mul_left (Real.exp (-d))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at s
  have nn : 0 ≤ 1 - survival d k := hD ▸ measureReal_nonneg
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) s.summable, s.tsum_eq,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  congr 1; ring

lemma survival_zero : survival d 0 = 1 := by simp [survival, Alive]

lemma survival_succ (hd : 0 ≤ d) (k : ℕ) : survival d (k+1) = 1 - Real.exp (-(d*survival d k)) :=
  side_prob hd true k

/-- The two sides are independent. -/
lemma both_prob (hd : 0 ≤ d) (k : ℕ) :
    (law d).real {τ | Side τ false k ∧ Side τ true k} = survival d (k+1)^2 := by
  have h := (sides_independent d).measure_inter_preimage_eq_mul _ _ (dead_meas k).compl (dead_meas k).compl
  have e : {τ | Side τ false k ∧ Side τ true k} = side false ⁻¹' (dead k)ᶜ ∩ side true ⁻¹' (dead k)ᶜ :=
    Set.ext fun τ => and_congr (side_iff τ _) (side_iff τ _)
  have p (b : Bool) : law d (side b ⁻¹' (dead k)ᶜ) = law d {τ | Side τ b k} :=
    congrArg _ (Set.ext fun τ => (side_iff τ b).symm)
  rw [e, measureReal_def, h, p, p, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, side_prob hd, side_prob hd,
    ← survival_succ hd, sq]

/-- The equation s = 1 - exp(-d s) has at most one positive solution. -/
lemma root_unique (hd : 0 < d) {s t : ℝ} (s0 : 0 < s) (t0 : 0 < t) (hs : s = 1 - Real.exp (-(d*s)))
    (ht : t = 1 - Real.exp (-(d*t))) : s = t := by
  have aux {s t : ℝ} (s0 : 0 < s) (st : s < t) (hs : s = 1 - Real.exp (-(d*s)))
      (ht : t = 1 - Real.exp (-(d*t))) : False := by
    have t0 := s0.trans st
    have c := strictConvexOn_exp.2 (Set.mem_univ (-(d*t))) (Set.mem_univ 0) (by simp [hd.ne', t0.ne'])
      (div_pos s0 t0) (div_pos (sub_pos.2 st) t0) (by field_simp; ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at c
    rw [show s/t*(-(d*t)) = -(d*s) by field_simp, show Real.exp (-(d*s)) = 1-s by linarith,
      show Real.exp (-(d*t)) = 1-t by linarith, show s/t*(1-t)+(t-s)/t = 1-s by field_simp; ring] at c
    exact lt_irrefl _ c
  rcases lt_trichotomy s t with h | h | h
  · exact (aux s0 h hs ht).elim
  · exact h
  · exact (aux t0 h ht hs).elim

lemma le_survival (hd : 0 ≤ d) {s : ℝ} (hs : s = 1 - Real.exp (-(d*s))) (k : ℕ) : s ≤ survival d k := by
  induction k with
  | zero => rw [survival_zero, hs]; linarith [Real.exp_pos (-(d*s))]
  | succ k ih =>
    rw [survival_succ hd, hs]
    have : Real.exp (-(d*survival d k)) ≤ Real.exp (-(d*s)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ih hd))
    linarith

/-- **The survival probabilities decrease to the positive root.** -/
theorem survival_tendsto (hd : 0 < d) {s : ℝ} (s0 : 0 < s) (hs : s = 1 - Real.exp (-(d*s))) :
    Tendsto (survival d) atTop (𝓝 s) := by
  have anti : Antitone (survival d) := by
    refine antitone_nat_of_succ_le fun k => ?_
    induction k with
    | zero => rw [survival_zero]; exact measureReal_le_one
    | succ k ih =>
      rw [survival_succ hd.le (k+1)]; conv_rhs => rw [survival_succ hd.le k]
      exact sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ih hd.le))) 1
  have lim := tendsto_atTop_ciInf anti ⟨s, by rintro _ ⟨k, rfl⟩; exact le_survival hd.le hs k⟩
  set L := ⨅ k, survival d k
  have fix : L = 1 - Real.exp (-(d*L)) := by
    refine tendsto_nhds_unique (lim.comp (tendsto_add_atTop_nat 1)) ?_
    refine Tendsto.congr (fun k => (survival_succ hd.le k).symm) ?_
    exact ((Real.continuous_exp.tendsto _).comp (lim.const_mul d).neg).const_sub 1
  rw [root_unique hd s0 (s0.trans_le (ge_of_tendsto' lim (le_survival hd.le hs))) hs fix]
  exact lim

end SparseLaw.Agenda
