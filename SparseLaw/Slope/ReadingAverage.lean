module

public import SparseLaw.Slope.PoissonConvergence

@[expose] public section


/-! # Uniform supercritical comparisons under arbitrary segment averages -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open PoissonLaw Survival Skipped
variable {D L : Lists} {e : ℝ} {z : RealLaw}
  (p : ∀ᵐ x ∂z.law, 0 < x) (ρ : Measure UnitSeg) [IsProbabilityMeasure ρ]

lemma averaged (h : ∀ t, Compared (D.atPoint p t).data L.data e) :
    Compared (D.average p ρ) L.data e := by
  constructor
  intro A B k
  let f := k.run (D.average p ρ)
  let c := ∫ z, k.run L.data z ∂L.data.μ
  have i : Integrable f (D.average p ρ).μ :=
    .of_bound (k.measurable _).aestronglyMeasurable A
      ((D.average p ρ).valid.mono fun _ v => k.bound _ _ v.1 v.2.1)
  have j : Integrable (fun u => ∫ y, f y ∂(D.atPoint p u).data.μ) ρ := by
    change Integrable f ((D.kernel p ∘ₖ Kernel.const Unit ρ) ()) at i
    exact i.integral_comp
  have t : (∫ z, f z ∂(D.average p ρ).μ)-c =
      ∫ u, (∫ y, f y ∂(D.atPoint p u).data.μ)-c ∂ρ := by
    rw [integral_sub j (integrable_const _),integral_const,probReal_univ,one_smul,
      D.integrate p ρ i]
  rw [t,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := B*e) ?_).trans_eq (by simp)
  refine .of_forall fun u => ?_
  let T := (D.atPoint p u).data
  have g : f =ᵐ[T.μ] k.run T := by
    filter_upwards [T.valid] with y v
    have a := k.change (P := D.average p ρ) (R := T) (z := y) (y := y)
      ⟨le_rfl,Rel.refl le_rfl D.dp.le,Rel.refl le_rfl D.hq.le,
        Rel.refl le_rfl v.1,Rel.refl le_rfl v.2.1,Rel.refl le_rfl v.2.2.le⟩
    rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at a
    exact a
  rw [integral_congr_ae g]
  exact (h u).readings k

namespace Compared
variable {Q P : Skipped}

lemma mass (h : Compared Q P e) (v : e ≤ 1) :
    Q.branch.mass ≤ P.branch.mass+2 := by
  let k : Reading 1 1 := ⟨fun _ _ => 1,fun _ => measurable_const,zero_le_one,le_rfl,
    fun _ _ _ _ => abs_one.le,fun h => by rw [sub_self,abs_zero,one_mul]; exact h.pos⟩
  have a := (abs_le.mp (h.readings k)).2
  simp only [k,integral_const,smul_eq_mul,mul_one,one_mul] at a
  have j (R : Skipped) : R.branch.mass = R.μ.real univ+R.μ.real univ := by
    change (R.both univ).toReal = _
    rw [Skipped.both,add_apply,Measure.map_apply (mt _) MeasurableSet.univ,
      Measure.map_apply (mt _) MeasurableSet.univ,preimage_univ,preimage_univ,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  rw [j,j]
  linarith only [a,v]

lemma compare (h : Compared Q P e) {K : ℝ} {f : Test} (b : Bounded K f) (j : Bool) (u : ℝ) :
    |Q.observe j f u-P.observe j f u| ≤ 28*K*e := by
  have p := b.nn
  let w : Reading (2*K) (28*K) :=
    ⟨fun P => P.entry j f u,fun P => P.measured _ _ _,by positivity,by linarith,
      fun _ _ => entry_bound b j u,fun h => h.estimate b j u⟩
  exact h.readings w

/-- The positive operator uses the sum of the two first-power terms. -/
lemma positive (h : Compared Q P e) {K : ℝ} {f : Test} (k : Bounded K f) (u : ℝ) :
    |Q.branch.K f u-P.branch.K f u| ≤ 28*K*e := by
  have p := k.nn
  rw [Q.one,P.one]
  apply h.readings (A := 2*K) (B := 28*K)
    ⟨fun R => R.eval 1 f u,fun R => R.meval _ _ _,by positivity,by linarith,?_,?_⟩
  · intro R z s t
    obtain ⟨a,b,m⟩ := R.range u s t
    simp only [Skipped.eval,pow_one,two_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg a]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (k.bound _)
    rw [abs_mul,abs_of_nonneg b]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (k.bound _)
  intro R S δ z y v
  obtain ⟨x,y',c,b⟩ := v.entries u
  obtain ⟨a₁,b₁,m⟩ := R.range u v.same.x0 v.cross.x0
  obtain ⟨a₂,b₂,n⟩ := S.range u v.same.y0 v.cross.y0
  have d := v.pos
  have g {a b s t : ℝ} (r : Rel (5*δ) a b) (i : a ≤ 1) (j : b ≤ 1)
      (l : |s-t| ≤ 4*δ) : |a*f s-b*f t| ≤ 14*K*δ := by
    have w := Probe.diff_mul (show |a| ≤ 1 by rwa [abs_of_nonneg r.x0]) (k.bound _)
      (r.diff (by positivity) i j) ((k.lip s t).trans (mul_le_mul_of_nonneg_left l p))
    linarith only [w,mul_nonneg p d]
  simp only [Skipped.eval,pow_one]
  exact (Probe.sum_error (g c (by linarith) (by linarith) x)
    (g b (by linarith) (by linarith) y')).1.trans_eq (by ring)

end Compared

theorem robust (f : Stationary.Fixed L.d L.q 0 L.withZero.law) :
    ∃ ε > (0:ℝ), ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ Q : Skipped,
      Compared Q L.data ε → Q.branch.Higher C ∧ Q.Dual C := by
  obtain ⟨A,K,k,b,η,r,C,c,g⟩ := L.comparison f (L.data.branch.mass+2)
  have a := A.dp
  let ε := min 1 (min (η/28) (A.δ/2/(28*K)))
  have t : ε ≤ 1 ∧ ε ≤ η/28 ∧ ε ≤ A.δ/2/(28*K) :=
    ⟨min_le_left _ _,le_min_iff.mp (min_le_right _ _)⟩
  refine ⟨ε,by unfold ε; positivity,C,c,fun Q h => g Q ⟨h.mass t.1,?_,?_⟩⟩
  · intro u
    have v := (abs_le.mp (h.compare b true u)).2
    rw [observe_J,observe_J] at v
    have i := (le_div_iff₀ (by positivity : 0 < 28*K)).mp t.2.2
    linarith only [A.loss u,v,i]
  intro y j u
  have v := h.compare (Cubic.bounded_unit j) false u
  rw [observe_L,observe_L] at v
  exact v.trans (by linarith only [(le_div_iff₀ (by norm_num : (0:ℝ) < 28)).mp t.2.1])

end SparseLaw.Slope.LogInsert.Lists
