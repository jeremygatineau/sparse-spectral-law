module

public import SparseLaw.Slope.ConditionalJetGainSlopes

@[expose] public section


/-! # The selected law meets the divided-difference hypotheses -/
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree Parameters Slope.Survival.Corner Slope.Survival.Corner.Trial

abbrev Degree (D : ℝ≥0) := {d : ℝ≥0 // 1 < (d:ℝ) ∧ (d:ℝ) ≤ D}
def degree {D : ℝ≥0} (i : Degree D) := parameters i.property.1

variable {D : ℝ≥0}
def near (D : ℝ≥0) : Filter (Node (Degree D)) := ⊤ ×ˢ 𝓝[≥] (0:ℝ)

lemma small_interval {r : ℝ} (p : 0 < r) : ∀ᶠ i in near D, i.2 ∈ Icc 0 r :=
  tendsto_snd.eventually (Icc_mem_nhdsGE p)

structure Family (D : ℝ≥0) where
  Y : Node (Degree D) → Ω → ℝ
  t : Node (Degree D) → ℝ
  δ : Node (Degree D) → ℝ
  meas : ∀ i, Measurable (Y i)
  actual : ∀ᶠ i in near D, Chosen i.1.property.1 D i.2 (Y i) (t i) (δ i)

theorem family_exists (cap : 1 < (D:ℝ)) : Nonempty (Family D) := by
  classical
  obtain ⟨r,p,h⟩ := choose_family D cap
  choose Y t δ H using fun i : Degree D => h i.property.1 i.property.2
  let Z := fun i : Node (Degree D) => if i.2 ∈ Icc 0 r then Y i.1 i.2 else 0
  refine ⟨Z,fun i => t i.1 i.2,fun i => δ i.1 i.2,?_,?_⟩
  · intro z
    unfold Z
    split
    next e => exact (H z.1 z.2 e).data.1
    exact measurable_const
  filter_upwards [small_interval p] with i e
  unfold Z
  rw [ite_eq_left e]
  exact H _ _ e

namespace Family
variable (R : Family D)

lemma control : Tame (base degree) (near D) R.Y := by
  refine ⟨R.meas,fun j p => ?_⟩
  obtain ⟨M,h,b⟩ := Trial.uniform D j
  refine ⟨M,zero_le_one.trans h,?_⟩
  filter_upwards [R.actual] with i a
  exact a.moments i.1.property.2 p h fun T => (b T).2

lemma cap : ∀ᶠ i in near D, (base degree i).d ≤ D :=
  .of_forall fun i => i.1.property.2

lemma small : ∀ᶠ i in near D, R.t i ∈ Icc 0 (2*i.2) := by
  obtain ⟨_,p,_,_,h⟩ := Chosen.scalars D
  filter_upwards [R.actual,small_interval p] with i e v
  exact (h e e v.2 v.2).1

lemma known (h : 1 < (D:ℝ)) : Known D (base degree) (near D) Prod.snd R.t R.Y := by
  have p := zero_lt_one.trans h
  have u := R.control
  have m := (u.mul (u.side cap false)).mul (u.side cap true)
  have a := small_interval (D := D) (by positivity : 0 < 1/(8*(D:ℝ)))
  have q : ∀ᶠ i in near D, 1 ≤ (base degree i).d*(1-(base degree i).s*i.2) := by
    filter_upwards [a,cap] with i e d
    let P := base degree i
    have v := (purePower_bound P.hd d P.hs P.eq e (le_refl 2)).1
    exact (by linarith only [P.hd] : 1 ≤ 1+3*(P.d-1)/4).trans v
  refine ⟨cap,a,?_,R.small.mono fun _ e => e.1,u,R.actual.mono fun _ e => e.data.2.2.1,?_,?_⟩
  · have t : Tendsto Prod.snd (near D) (𝓝 (0:ℝ)) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    exact squeeze_zero' (R.small.mono fun _ e => e.1) (R.small.mono fun _ e => e.2)
      (by simpa using t.const_mul 2)
  · filter_upwards [R.actual,m.integrable,u.integrable,R.small,q] with i e b c l j
    obtain ⟨f,y,v,r⟩ := e.data
    rcases e with ⟨_,_,_,z⟩|⟨T,w,t,_,_⟩
    · exact (by norm_num : (1:ℝ)/4 ≤ 1/2).trans ((base degree i).lower_initial z b)
    have k : 0 < R.t i := by
      rw [t,tilt]
      exact div_pos T.dpow (zero_lt_one.trans_le T.denom)
    exact (base degree i).lower_positive j (w.symm ▸ T.wp) k l.2 f c v y r b
  filter_upwards [R.actual,R.small,q] with i e t j
  obtain ⟨_,y,_,r⟩ := e.data
  let P := base degree i
  filter_upwards [P.cleared j t.1 y r,y,P.sums_nn y] with z v b l
  exact ⟨v.1,b,v.2.1,l false _,by rw [← mul_assoc]; exact v.2.2⟩

theorem regular (h : 1 < (D:ℝ)) (k : ℕ) :
    Regular k degree (near D) R.Y ∧ Regular k degree (near D) (fun i _ => R.t i) :=
  implicit_regular h (R.known h) k (gain_regular cap (R.known h).width k)

end Family
end SparseLaw.Slightly.ConditionalJet
