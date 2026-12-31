module

public import SparseLaw.Slope.PoissonRestore
public import SparseLaw.Slope.SkippedAdjoint

@[expose] public section


/-! # Inversion at an arbitrary supercritical fixed law -/
open MeasureTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open PoissonLaw Survival Stationary Skipped
variable (L : Lists)

def harmonic (f : Fixed L.d L.q 0 L.withZero.law) : L.data.branch.Harmonic := by
  let b : Base := ⟨L.d,L.q,L.withZero,L.hd,L.hq,f,Segment.nz L.split⟩
  have v (u : ℝ) := b.normalized (L.conditioned f) (exp_pos u)
  refine ⟨L.weight,fun u => ENNReal.toReal_pos (v u).2.2.ne'
    (L.finite_weight (exp_pos u).le),?_,?_⟩
  · intro u
    rw [L.data.one]
    have e := (L.evaluate 1 one_pos u).trans (v u).1
    have h : 0 ≤ L.data.action 1 L.weight u := by
      apply integral_nonneg_of_ae
      filter_upwards [L.data.valid] with z hz
      obtain ⟨a,t,_⟩ := L.data.range u hz.1 hz.2.1
      exact add_nonneg (mul_nonneg (pow_nonneg a _) ENNReal.toReal_nonneg)
        (mul_nonneg (pow_nonneg t _) ENNReal.toReal_nonneg)
    exact (ENNReal.toReal_ofReal h).symm.trans (congrArg ENNReal.toReal e)
  intro u
  rw [L.data.two]
  have t := (L.evaluate 2 (by decide) u).trans_lt (v u).2.1
  exact (le_max_left (L.data.action 2 L.weight u) 0).trans_lt
    ((ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (L.finite_weight (exp_pos u).le)).mpr t)

lemma gauge_estimate {M : ℝ} (b : 0 ≤ M) : Bounded (1+2*M) (gauge b) := by
  refine ⟨by positivity,fun u => ?_,fun u v => ?_⟩
  · obtain ⟨r,t⟩ := W_bounds b (exp_pos u).le
    exact (abs_of_nonneg (zero_le_one.trans r)).trans_le (t.trans (by linarith))
  have h := (Rel.exp_pair (x := u) (y := v) le_rfl).W_diff (abs_nonneg _) b
  exact h.trans (by linarith [abs_nonneg (u-v)])

lemma weight_combined {M t : ℝ} (b : 0 ≤ M) (p : 0 < t) :
    Bounded (3*L.d + t*(1+2*M)) (L.weight + t • gauge b) := by
  have i := L.bounded_weight
  have j := gauge_estimate b
  refine ⟨by positivity,fun u => ?_,fun u v => ?_⟩
  · change |L.weight u + t*gauge b u| ≤ _
    refine (abs_add_le _ _).trans (add_le_add (i.bound _) ?_)
    rw [abs_mul,abs_of_pos p]
    exact mul_le_mul_of_nonneg_left (j.bound _) p.le
  change |L.weight u+t*gauge b u-(L.weight v+t*gauge b v)| ≤ _
  rw [add_sub_add_comm,← mul_sub,add_mul,mul_assoc t]
  refine (abs_add_le _ _).trans (add_le_add (i.lip _ _) ?_)
  rw [abs_mul,abs_of_pos p]
  exact mul_le_mul_of_nonneg_left (j.lip _ _) p.le

theorem comparison (f : Fixed L.d L.q 0 L.withZero.law) (D : ℝ) :
    ∃ A : L.data.branch.Loss, ∃ K > (0:ℝ), Bounded K A.w ∧
      ∃ η > (0:ℝ), ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ Q : Skipped,
        L.data.branch.Near A Q.branch D η → Q.branch.Higher C ∧ Q.Dual C := by
  obtain ⟨G,w,_⟩ := L.drift
  obtain ⟨z⟩ := L.opposite
  let T := L.harmonic f
  obtain ⟨A,t,p,e⟩ := L.data.branch.loss_weight G T
  rw [w] at e
  have b : 0 ≤ L.height := L.height_eq.symm ▸ L.axes.nonneg
  have h : Bounded (3*L.d+t*(1+2*L.height)) A.w := e.symm ▸ L.weight_combined b p
  obtain ⟨η,r,u⟩ := L.data.branch.control (Ξ := Bool × Residual) G
    (L.data.branch.trivial G T z) A (max 0 D)
  choose B c l using fun n : ℕ => Skipped.powers (n+1)
  let C := fun n => Branch.cost A.w (A.δ/2) (B n) (max 0 D) η⁻¹ n
  have g (n : ℕ) : 0 < C n := Branch.cost_pos (inv_pos.mpr r) (c n) (le_max_left _ _) n
  refine ⟨A,_,by positivity,h,η,r,C,g,fun Q i => ?_⟩
  have m : Q.branch.Margin A.w A.l (A.δ/2) := ⟨A.lp,half_pos A.dp,A.lo,i.2.1⟩
  have b' := i.1.trans (le_max_right 0 D)
  have a := Branch.hierarchy m b' (inv_pos.mpr r) (u Q.branch ⟨b',i.2⟩) (B := B)
    (fun n => l n Q)
  exact ⟨a,Q.dual g a⟩

theorem inverse (f : Fixed L.d L.q 0 L.withZero.law) :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ L.data.branch.Higher C ∧ L.data.Dual C := by
  obtain ⟨A,_,_,_,η,p,C,h,j⟩ := L.comparison f L.data.branch.mass
  exact ⟨C,h,j _ ⟨le_rfl,fun u => (A.loss u).trans
    (sub_le_sub_left (half_lt_self A.dp).le _),by simp [p.le]⟩⟩

end SparseLaw.Slope.LogInsert.Lists
