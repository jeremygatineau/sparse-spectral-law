module

public import SparseLaw.Slope.PoissonSpeedMoment

@[expose] public section


/-! # Speed bounds uniform in all lists at the critical face -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.Survival.Critical
open LogInsert LogInsert.Inward Length Slightly
variable {x : ℝ} (P : Critical x)

def coord (i : ℕ) := (1-(P.p i:ℝ))/P.ε i

lemma price_coord (i : ℕ) : Inward.price (P.d i-1) (P.coord i) = (P.p i:ℝ) := by
  unfold Inward.price coord
  change 1-P.ε i*((1-(P.p i:ℝ))/P.ε i) = _
  rw [mul_div_cancel₀ _ (P.eps i).ne',sub_sub_cancel]

lemma cost_limit (n : ℕ) :
    Tendsto (fun i => cost n (P.d i) (P.coord i)) atTop (𝓝 ((n.factorial:ℝ)*0^n)) := by
  simp only [cost,P.price_coord]
  simpa only [one_pow,div_one] using!
    ((P.eps_limit.pow n).const_mul (n.factorial:ℝ)).div (P.q_limit.pow (n+1)) (by simp)

lemma speed_scale :
    Tendsto (fun i => P.ε i/(1-P.r i)) atTop (𝓝 (1/3)) := by
  simpa only [inv_div,one_div] using P.branch_gap.inv₀ (by norm_num)

theorem speed_moments (n k : ℕ) :
    ∀ᶠ i in atTop,
      (∫ s, |iteratedDeriv (n+1) (Inward.shift (P.d i) (P.r i) s) (P.coord i)|^k ∂expo) ≤
        ((n.factorial:ℝ)*0^n/3+1)^k*k.factorial := by
  have a := (P.cost_limit n).mul P.speed_scale
  rw [← mul_div_assoc,mul_one] at a
  filter_upwards [a.eventually (gt_mem_nhds (lt_add_one _))] with i h
  have q : 0 < Inward.price (P.d i-1) (P.coord i) := by rw [P.price_coord]; exact (P.p i).2.1
  have r : P.r i < 1 := (P.selected i).lt
  have e := P.eps i
  have l := sub_pos.mpr r
  have c : 0 ≤ cost n (P.d i) (P.coord i) := by unfold cost; have := sub_pos.mpr (P.hd i); positivity
  exact (Inward.moments (P.hd i) q (P.selected i).rp r n k).2.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.le _) (by positivity))

theorem uniform_lists (n : ℕ) :
    ∀ᶠ i in atTop, ∀ s > (0:ℝ), ∀ U V : ℝ, 0 ≤ U*V →
      |iteratedDeriv (n+1) (Inward.output (P.d i) (P.r i) s U V) (P.coord i)| ≤
        ((n.factorial:ℝ)*0^n+1)*(s+1) := by
  filter_upwards [(P.cost_limit n).eventually (gt_mem_nhds (lt_add_one _)),
    P.speed_scale.eventually (gt_mem_nhds (by norm_num : (1:ℝ)/3 < 1)),
    P.eps_limit.eventually (gt_mem_nhds zero_lt_one)] with i b w l s m U V v
  have q : 0 < Inward.price (P.d i-1) (P.coord i) := by rw [P.price_coord]; exact (P.p i).2.1
  have r : P.r i < 1 := (P.selected i).lt
  have t : 0 < P.r i := (P.selected i).rp
  have a := sub_pos.mpr r
  have j : (index (P.r i) s:ℝ)*P.ε i ≤ s := by
    have g := (Nat.floor_le (div_pos m (neg_pos.mpr (log_neg t r))).le).trans
      (div_le_div_of_nonneg_left m.le a (by linarith [log_le_sub_one_of_pos t]))
    refine (mul_le_mul_of_nonneg_right g (P.eps i).le).trans ?_
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_of_le_one_right m.le w.le
  obtain ⟨z,u⟩ := jet_bounds (P.hd i) q n (le_refl 0)
  obtain ⟨y,k⟩ := jet_bounds (P.hd i) q n v
  have c : 0 ≤ cost n (P.d i) (P.coord i) := by unfold cost; have := sub_pos.mpr (P.hd i); positivity
  rw [output_jet (P.hd i) q v,abs_of_nonneg (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b.le (by positivity : 0 ≤ s+1))
  rw [mul_add,mul_one]
  refine add_le_add ((mul_le_mul_of_nonneg_left u (by positivity)).trans ?_)
    (k.trans (mul_le_of_le_one_right c l.le))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left j c

end SparseLaw.Slope.Survival.Critical
