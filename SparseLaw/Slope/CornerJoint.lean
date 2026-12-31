module

public import SparseLaw.Slope.CornerPair

@[expose] public section


/-! # Joint selection gives the required normalized coupling -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner
open PoissonLaw Stationary Shared
local notation "E" => ENNReal.ofReal
variable {d : ℝ≥0} {D : ℝ} (T : Bool → Trial d D)

theorem joint_exists : Nonempty (Coupled T) := by
  have hd := (T true).hd
  let q := fun i => (T i).q
  let v := fun n : ℕ => 1/((n:ℝ)+1)
  have p (n : ℕ) : 0 < v n := by unfold v; positivity
  have L : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨A,φ,f,l,F,M⟩ := Shared.selection hd q p L
  obtain ⟨Z,H,_⟩ := common_flags hd (q := q) (v := v ∘ φ) (fun _ => p _)
    (L.comp f.tendsto_atTop) l M
  let B := A.map (normalizeAt T)
  have n := (normalizeAt T).continuous.measurable
  have e : (A : Measure Vec).map (normalizeAt T) = (B : Measure Vec) := rfl
  have x (i : Bool) : (B : Measure Vec).map (observe i) = (T i).X.law := by
    rw [← e,Measure.map_map (observe_cont i).measurable n]
    change _ = (law hd (q i)).law.map (fun x => x/(T i).μ)
    rw [← M,Measure.map_map (by fun_prop) (observe_cont i).measurable]
    exact Measure.map_congr (.of_forall fun z => at_apply T z i)
  let r := d*(s d).toNNReal
  have t : sums d d (A : Measure Vec) = E (1-s d) • Measure.dirac 0 + rest r d (Z : Measure Vec) 1 := by
    have a := (live_spec hd (q true)).survival (spec hd (q true)).1.1
      (zero_lt_one.trans hd) (q true).2.1
    have j : (r:ℝ) = d*s d := by simp [r,Real.coe_toNNReal _ (Trial.sp hd).le]
    have b : exp (-r) = 1-s d := by rw [j]; unfold s; linarith only [a]
    rw [thinning _ _ H d]
    change rest r d (Z : Measure Vec) 0 = _
    rw [rest_succ,no_child,b]
  have g := scale_sums T A B e
  have w : sums d d (B : Measure Vec) =
      E (1-s d) • Measure.dirac 0 + (rest r d (Z : Measure Vec) 1).map (normalizeAt T) := by
    rw [← g,t,Measure.map_add _ _ n,Measure.map_smul _ n.aemeasurable,
      Measure.map_dirac' n,map_zero]
  obtain ⟨V,c,j⟩ := live_input T B x _ w
  refine ⟨⟨B,V,x,j,?_,by rw [w,c]⟩⟩
  rw [← g,Measure.map_prod_map _ _ n n,Measure.map_map (mat T) (n.prodMap n),
    update_scale,← Measure.map_map n (mup _),show _ = (A : Measure Vec) from F,e]

end SparseLaw.Slope.Survival.Corner
