module

public import SparseLaw.Slope.CriticalResponse
public import SparseLaw.Slope.SplitResponse

@[expose] public section


/-! # The moving physical solution after eliminating singlets -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival.Critical
open LogInsert PoissonLaw Slightly

variable {x : ℝ} (P : Critical x)

lemma pair_eq (n : ℕ) : (P.selected n).pair = (P.b n).pair := by
  unfold Base.pair Base.inputs
  rw [(P.split n).thin]
  rfl

lemma response_eq (n : ℕ) {k : C1}
    (h : (P.b n).probe.system 1 k = (P.b n).probe.forcing) :
    (P.selected n).data.branch.system 1 ((P.selected n).shortResponse k) =
      (P.selected n).data.forcing := by
  apply Lists.transformed
  intro u
  rw [P.pair_eq]
  let b := P.b n
  have e : (b.probe.system 1 k).val u = b.probe.G u := by rw [h]; rfl
  rw [Probe.system_val,one_mul,Probe.operator_val,Probe.L_eq] at e
  refine e.trans ?_
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  change -(2*(b.d:ℝ)) * (b.probe.r (exp u) z * b.probe.diag (exp u) z) =
    (b.d:ℝ)*(-2 * (b.probe.r (exp u) z * b.probe.diag (exp u) z))
  ring

def response (p : 0 < x) : C1 :=
  (Cubic.inverse p).choose_spec.2 1 ⟨zero_le_one,le_rfl⟩
    (@Cubic.data (x-1) (fix (x-1)) (fix_fixed p).prob).forcing |>.exists.choose

lemma response_spec (p : 0 < x) :
    (Cubic.operator p).system 1 (response p) =
      (@Cubic.data (x-1) (fix (x-1)) (fix_fixed p).prob).forcing :=
  ((Cubic.inverse p).choose_spec.2 1 ⟨zero_le_one,le_rfl⟩
    (@Cubic.data (x-1) (fix (x-1)) (fix_fixed p).prob).forcing).exists.choose_spec.1

theorem response_values (k : ℕ → C1)
    (h : ∀ n, (P.b n).probe.system 1 (k n) = (P.b n).probe.forcing) :
    Tendsto (fun n => ((P.selected n).shortResponse (k n)).val)
      atTop (𝓝 (response P.pos).val) := by
  let _ := (fix_fixed P.pos).prob
  let F := fix_fixed P.pos
  let V := (Cubic.data (x-1) (fix (x-1))).branch
  obtain ⟨D⟩ := Cubic.drift F
  obtain ⟨B⟩ := Cubic.opposite F
  have a := Cubic.perturb F (fun n => (P.selected n).data) (fun n => (P.selected n).single)
    (fun n => (P.selected n).gain) (fun n => (P.selected n).error)
    P.degree P.q_limit (P.residual_logs P.z (fun n => (P.split n).active) P.live_logs)
    P.gain_limit_logs (fun n => (P.selected n).single_pos) (fun n => (P.selected n).gain_pos)
    P.error_limit (fun n => (P.selected n).approx)
  exact Skipped.values D (V.trivial D (Cubic.harmonic F) B) _ a (response_spec P.pos) _
    (fun n => P.response_eq n (h n)) P.selected_inverse

end SparseLaw.Slope.Survival.Critical
