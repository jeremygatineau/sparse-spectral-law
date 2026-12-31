module

public import SparseLaw.Slope.BranchMaximum

@[expose] public section


/-! # Propagate a signed extremum along a single opposite branch -/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Branch
variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] (P : Branch Ω)

structure Opposite where
  z : Ω
  support : z ∈ P.law.support
  C : ℝ
  a : ℝ
  d : ℝ
  cp : 0 < C
  ap : 0 < a
  dp : 0 < d
  neg : ∀ u, P.c u z < 0
  state : ∀ u, P.next u z = log (opposite C a d (exp u))
  cc : ∀ u, ContinuousAt (P.c u) z
  cn : ∀ u, ContinuousAt (P.next u) z

private lemma at_support {f g : Ω → ℝ} {z : Ω} (hz : z ∈ P.law.support)
    (a : ContinuousAt f z) (b : ContinuousAt g z) (h : ∀ᵐ y ∂P.law, f y = g y) :
    f z = g z := by
  by_contra n
  have e := Measure.mem_support_iff_forall _ |>.mp hz {y | f y ≠ g y}
    (((a.sub b).eventually_ne (sub_ne_zero.mpr n)).mono fun y h => sub_ne_zero.mp h)
  exact e.ne' (ae_iff.mp h)

lemma step (F : P.Harmonic) (B : P.Opposite) {γ : ℝ} (g : γ ∈ Icc (0:ℝ) 1)
    (k : Test) (eq : ∀ u, k u = γ * P.L k u) (u : ℝ)
    (p : k u ≠ 0) (m : ∀ v, |k v / F.H v| ≤ |k u / F.H u|) :
    k (P.next u B.z) / F.H (P.next u B.z) = -(k u / F.H u) := by
  let M := |k u / F.H u|
  have j (v : ℝ) : |k v| ≤ M * F.H v := by
    have a : |k v / F.H v| ≤ M := m v
    rwa [abs_div,abs_of_pos (F.pos _),div_le_iff₀ (F.pos _)] at a
  have e : M * F.H u = |k u| := by
    rw [show M = _ from abs_div (k u) (F.H u),abs_of_pos (F.pos u),div_mul_cancel₀ _ (F.pos u).ne']
  have l := P.value_le k F.H j u
  rw [F.eq,e] at l
  have one : γ = 1 := by
    refine g.2.eq_or_lt.resolve_right fun t => ?_
    have a := mul_lt_of_lt_one_left (abs_pos.mpr p) t
    exact a.not_ge (calc |k u| = γ*|P.L k u| := by
                          conv => lhs; rw [eq u,abs_mul,abs_of_nonneg g.1]
                        _ ≤ _ := mul_le_mul_of_nonneg_left l g.1)
  obtain ⟨s,hs,sg⟩ : ∃ s : ℝ, |s| = 1 ∧ s*k u = |k u| := by
    rcases le_total 0 (k u) with h|h
    · exact ⟨1,abs_one,by simp [abs_of_nonneg h]⟩
    · exact ⟨-1,by simp,by simp [abs_of_nonpos h]⟩
  have c : s * P.L k u = M * P.K F.H u := by
    rw [F.eq,e,← sg,eq u,one,one_mul]
  unfold L K at c
  rw [← integral_const_mul,← integral_const_mul] at c
  have a : ∀ᵐ z ∂P.law, s*P.term k u z ≤ M*(|P.c u z| * F.H (P.next u z)) := by
    refine .of_forall fun z => (le_abs_self _).trans ?_
    rw [abs_mul,hs,one_mul,term,abs_mul,mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (j _) (abs_nonneg _)
  have t := (integral_eq_iff_of_ae_le ((P.it k u).const_mul s)
    ((P.K_int F.H u).const_mul M) a).mp c
  have y := P.at_support B.support
    (continuousAt_const.mul ((B.cc u).mul (k.continuous.continuousAt.comp (B.cn u))))
    (continuousAt_const.mul ((B.cc u).abs.mul (F.H.continuous.continuousAt.comp (B.cn u)))) t
  change s*(P.c u B.z * k (P.next u B.z)) = M*(|P.c u B.z| * F.H (P.next u B.z)) at y
  rw [abs_of_neg (B.neg u)] at y
  have z : s*k (P.next u B.z) = -M*F.H (P.next u B.z) := by
    apply mul_left_cancel₀ (B.neg u).ne
    linarith only [y]
  have sn : s ≠ 0 := abs_pos.mp (hs.symm ▸ (one_pos : (0:ℝ) < 1))
  apply mul_left_cancel₀ sn
  rw [← mul_div_assoc,z,neg_mul,neg_div,mul_div_cancel_right₀ _ (F.pos _).ne',
    mul_neg,← mul_div_assoc,sg,← e,mul_div_cancel_right₀ _ (F.pos _).ne']

theorem trivial (D : P.Drift) (F : P.Harmonic) (B : P.Opposite) : P.Trivial := by
  intro γ g k eq
  obtain ⟨x,m⟩ := P.maximum D F g k eq
  suffices k x / F.H x = 0 by
    ext u
    have v := m u
    rw [this,abs_zero,abs_nonpos_iff] at v
    exact (div_eq_zero_iff.mp v).resolve_right (F.pos u).ne'
  by_contra n
  let R := fun t => k (log t) / F.H (log t)
  have c : ContinuousOn R (Ioi 0) :=
    (k.continuous.div F.H.continuous (fun u => (F.pos u).ne')).comp_continuousOn
      (continuousOn_log.mono (fun _ h => (show (0:ℝ) < _ from h).ne'))
  refine n (alternating_zero B.cp B.ap B.dp c (exp_pos x) (by simp [R]) ?_)
  intro t ht a
  have v : k (log t) ≠ 0 := by
    intro h
    simp [R,h] at a
    exact n (abs_eq_zero.mp a.symm)
  have l := P.step F B g k eq (log t) v (fun u => (m u).trans_eq a.symm)
  rwa [B.state,exp_log ht] at l

theorem signed_inverse (D : P.Drift) (F : P.Harmonic) (B : P.Opposite) :
    ∃ C > (0:ℝ), ∀ γ ∈ Icc (0:ℝ) 1,
      ∀ y : C1, ∃! f : C1, P.system γ f = y ∧ ‖f‖ ≤ C*‖y‖ := by
  obtain ⟨A⟩ := P.loss D F
  exact P.inverse D (P.trivial D F B) A

end SparseLaw.Slope.LogInsert.Branch
