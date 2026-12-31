module

public import SparseLaw.Slope.ReadingAverage

@[expose] public section


/-! # A single supercritical neighbourhood for all orders

Allow both positive input laws, the degree, price and the probability
used for averaging to vary. No log moment of the nearby laws is used.
-/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open PoissonLaw Survival Stationary Stationary.Tree AmplitudeEdge

lemma mass_coordinate (L : Lists) : L.s = 1-Survival.chi L.d := by
  have h := (amplitude_limit L.hd).extinction_probability L.dp
  have i : 1-L.s < 1 := sub_lt_self _ L.hs
  have e : 1-L.s = exp (L.d*(1-L.s-1)) := by
    rw [show L.d*(1-L.s-1) = -(L.d*L.s) by ring,L.chi]
  have t : 1-L.s = Survival.chi L.d := h.2.2.2 _ i e
  linarith

abbrev Location := (ℝ × ℝ) × ProbabilityMeasure ℝ × ProbabilityMeasure ℝ

def location (L : Lists) (z : RealLaw) : Location :=
  (((L.d:ℝ),L.q),logLaw L.z,logLaw z)

variable {L : Lists} {D : ℕ → Lists} {z : ℕ → RealLaw}

theorem all_points (y : ∀ n, ∀ᵐ x ∂(z n).law, 0 < x)
    (l : Tendsto (fun n => (D n).location (z n)) atTop (𝓝 (L.location L.z)))
    {e : ℝ} (p : 0 < e) :
    ∀ᶠ n in atTop, ∀ u : UnitSeg, Compared ((D n).atPoint (y n) u).data L.data e := by
  have d : Tendsto (fun n => ((D n).d:ℝ)) atTop (𝓝 L.d) := l.fst_nhds.fst_nhds
  have q : Tendsto (fun n => (D n).q) atTop (𝓝 L.q) := l.fst_nhds.snd_nhds
  have s : Tendsto (fun n => (D n).s) atTop (𝓝 L.s) := by
    simp_rw [mass_coordinate]
    exact (chi_limit L.hd (fun n => (D n).hd) d).const_sub 1
  exact qualify (D := D) (L := L) (z := z) y d q s
    l.snd_nhds.fst_nhds l.snd_nhds.snd_nhds p

theorem readings_near {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ w in 𝓝 (L.location L.z), ∀ (R : Lists) (y : RealLaw) (j : ∀ᵐ x ∂y.law, 0 < x),
      R.location y = w → ∀ u, Compared (R.atPoint j u).data L.data ε := by
  let _ := TopologicalSpace.metrizableSpaceMetric Location
  by_contra! bad
  have g (n : ℕ) : ∃ (R : Lists) (y : RealLaw) (j : ∀ᵐ x ∂y.law, 0 < x) (u : UnitSeg),
      dist (R.location y) (L.location L.z) < 1/((n:ℝ)+1) ∧
      ¬ Compared (R.atPoint j u).data L.data ε := by
    obtain ⟨w,⟨R,y,j,e,u,k⟩,m⟩ := (bad.and_eventually
      (Metric.ball_mem_nhds _ (by positivity : 0 < 1/((n:ℝ)+1)))).exists
    exact ⟨R,y,j,u,e.symm ▸ m,k⟩
  choose U z j u r k using g
  have l := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (r n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨n,v⟩ := (all_points (D := U) (L := L) (z := z) j l p).exists
  exact k n (v (u n))

lemma at_zero (R : Lists) {y : RealLaw} (j : ∀ᵐ x ∂y.law, 0 < x) :
    R.atPoint j ⟨0,le_rfl,zero_le_one⟩ = R := by
  have e : blend R.z y ⟨0,le_rfl,zero_le_one⟩ = R.z := by
    cases R.z
    simp [blend]
  simp only [atPoint,e]

theorem neighbourhood (f : Fixed L.d L.q 0 L.withZero.law) :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ᶠ w in 𝓝 (L.location L.z),
      ∀ (R : Lists) (y : RealLaw) (j : ∀ᵐ x ∂y.law, 0 < x), R.location y = w →
        R.data.branch.Higher C ∧ R.data.Dual C ∧
        ∀ (ρ : Measure UnitSeg) [IsProbabilityMeasure ρ],
          (R.average j ρ).branch.Higher C ∧ (R.average j ρ).Dual C := by
  obtain ⟨ε,p,C,b,h⟩ := robust f
  refine ⟨C,b,?_⟩
  filter_upwards [readings_near (L := L) p] with w k R y j e
  have t := k R y j e
  have v := t ⟨0,le_rfl,zero_le_one⟩
  rw [R.at_zero j] at v
  obtain ⟨g,r⟩ := h _ v
  exact ⟨g,r,fun ρ _ => h _ (averaged j ρ t)⟩

open Skipped

def envelope (L : Lists) : Test :=
  gauge (show 0 ≤ L.height from L.height_eq.symm ▸ L.axes.nonneg)

/-- Both weights stay at their base values throughout the neighbourhood. -/
def Weighted (L : Lists) (x y b θ : ℝ) (Q : Skipped) : Prop :=
  (∀ u ∉ Icc x y, Q.branch.K L.envelope u ≤ L.envelope u - (1-L.axis)/2 ∧
    Q.branch.K L.envelope u ≤ θ*L.envelope u) ∧
  ∀ u, Q.branch.J (L.weight + b • L.envelope : Test) u ≤ θ*(L.weight + b • L.envelope : Test) u

theorem weighted_readings (f : Fixed L.d L.q 0 L.withZero.law) :
    ∃ x y : ℝ, x ≤ y ∧ ∃ b > (0:ℝ), ∃ θ < (1:ℝ), ∃ ε > (0:ℝ),
      ∀ Q, Compared Q L.data ε → L.Weighted x y b θ Q := by
  let g := 1-L.axis
  have p : 0 < g := sub_pos.mpr L.axes.small
  obtain ⟨D,w,a,x,y,i⟩ := L.axes.drift_gap (δ := 3*g/4) (by positivity)
    (by change 3*g/4 < g; linarith) L.height_eq
  have m : x ≤ y := nonempty_Icc.mp (i ▸ D.ne)
  obtain ⟨A,b,r,j⟩ := L.data.branch.loss_weight D (L.harmonic f)
  have e : D.W = L.envelope := w
  rw [e] at j
  change A.w = L.weight + b • L.envelope at j
  have h : 0 ≤ L.height := L.height_eq.symm ▸ L.axes.nonneg
  let K := 1+2*L.height
  let T := 3*(L.d:ℝ)+b*K
  have k : 0 < K := by unfold K; positivity
  have t : 0 < T := by unfold T; positivity
  have u : Bounded K L.envelope := gauge_estimate h
  have v : Bounded T A.w := j.symm ▸ L.weight_combined h r
  have l := A.dp
  let δ := min (g/2/K) (A.δ/2/T)
  let ε := min (g/4/(28*K)) (A.δ/2/(28*T))
  have dp : 0 < δ := by unfold δ; positivity
  refine ⟨x,y,m,b,r,1-δ,sub_lt_self _ dp,ε,by unfold ε; positivity,fun Q z => ⟨?_,?_⟩⟩
  · intro s o
    have loss := D.loss s (by rwa [i])
    rw [e,a] at loss
    have c := (abs_le.mp (z.positive u s)).2
    have d : 28*K*ε ≤ g/4 := (le_div_iff₀' (by positivity : 0 < 28*K)).mp (min_le_left _ _)
    have n : δ*L.envelope s ≤ g/2 := (mul_le_mul_of_nonneg_left
      (le_of_abs_le (u.bound s)) dp.le).trans ((le_div_iff₀ k).mp (min_le_left _ _))
    change _ ≤ L.envelope s-g/2 ∧ _
    constructor <;> linarith only [loss,c,d,n]
  intro s
  rw [← j]
  have c := (abs_le.mp (z.compare v true s)).2
  rw [observe_J,observe_J] at c
  have d : 28*T*ε ≤ A.δ/2 := (le_div_iff₀' (by positivity : 0 < 28*T)).mp (min_le_right _ _)
  have n : δ*A.w s ≤ A.δ/2 := (mul_le_mul_of_nonneg_left
    (le_of_abs_le (v.bound s)) dp.le).trans ((le_div_iff₀ t).mp (min_le_right _ _))
  linarith only [A.loss s,c,d,n]

theorem local_weights (f : Fixed L.d L.q 0 L.withZero.law) :
    ∃ x y : ℝ, x ≤ y ∧ ∃ b > (0:ℝ), ∃ θ < (1:ℝ), ∀ᶠ w in 𝓝 (L.location L.z),
      ∀ (R : Lists) (z : RealLaw) (j : ∀ᵐ x ∂z.law, 0 < x), R.location z = w →
        L.Weighted x y b θ R.data ∧ ∀ (ρ : Measure UnitSeg) [IsProbabilityMeasure ρ],
          L.Weighted x y b θ (R.average j ρ) := by
  obtain ⟨x,y,m,b,r,θ,t,ε,p,h⟩ := weighted_readings f
  refine ⟨x,y,m,b,r,θ,t,?_⟩
  filter_upwards [readings_near (L := L) p] with w k R z j e
  have a := k R z j e
  have v := a ⟨0,le_rfl,zero_le_one⟩
  rw [R.at_zero j] at v
  exact ⟨h _ v,fun ρ _ => h _ (averaged j ρ a)⟩

end SparseLaw.Slope.LogInsert.Lists
