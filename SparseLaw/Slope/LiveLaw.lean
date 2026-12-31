module

public import SparseLaw.Slope.PhysicalLimit

@[expose] public section


/-! # Weak continuity of the physical and live zero-width laws -/
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary Stationary.Tree LogInsert
abbrev Price := Ioo (0:ℝ) 1
variable {d : ℝ≥0} (hd : 1 < (d:ℝ))

def law (x : Price) := (selected hd x.2).choose

theorem spec (x : Price) : Selected d hd x (law hd x) := (selected hd x.2).choose_spec

def base (x : Price) : Base :=
  ⟨d,x,law hd x,hd,x.2.1,(spec hd x).1.1,(spec hd x).1.2⟩

def liveLaw (x : Price) := (live_exists hd x.2.1 (spec hd x).1.1 (spec hd x).1.2).choose

theorem live_spec (x : Price) : Split (1-chi d) (law hd x) (liveLaw hd x) :=
  (live_exists hd x.2.1 (spec hd x).1.1 (spec hd x).1.2).choose_spec

lemma approach (x : Price) : Tendsto (fun n : ℕ => ((x:ℝ),1/((n:ℝ)+1))) atTop
    (𝓝[quadrant] ((x:ℝ),0)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat,
    .of_forall fun n => ⟨x.2.1,show 0 < 1/((n:ℝ)+1) by positivity⟩⟩

theorem law_cont : Continuous fun x => pm (law hd x) := by
  apply continuous_iff_continuousAt.mpr
  intro x W w
  obtain ⟨U,u,c,i⟩ := exists_mem_nhds_isClosed_subset w
  have H := (spec hd x).2.eventually u
  rw [eventually_nhdsWithin_iff] at H
  have L : Tendsto (fun y : Price => ((y:ℝ),(0:ℝ))) (𝓝 x) (𝓝 ((x:ℝ),0)) :=
    continuous_subtype_val.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds
  change ∀ᶠ y in 𝓝 x, pm (law hd y) ∈ W
  filter_upwards [L.eventually H.eventually_nhds] with y h
  refine i (c.mem_of_tendsto ((spec hd y).2.comp (approach y)) ?_)
  exact (approach y).eventually (eventually_nhdsWithin_iff.mpr h)

theorem log_cont : Continuous fun x => logLaw (liveLaw hd x) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_seq_tendsto.mpr fun v V => ?_
  exact log_limit (live_spec hd x).active (live_limit (live_spec hd x)
    (fun n => live_spec hd (v n)) (((law_cont hd).tendsto x).comp V))

theorem comparison (x : Price) :
    ∃ C > (0:ℝ), ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, ∀ f : C1,
    |(1-chi d)*(Segment.live (liveLaw hd z) (anti f.val) -
      Segment.live (liveLaw hd y) (anti f.val))| ≤ C*‖f‖*|Real.log z-Real.log y| := by
  obtain ⟨C,c,U,u,V,v,J⟩ := (base hd x).compare_live (live_spec hd x)
  have h : ∀ᶠ y : Price in 𝓝 x, logLaw (liveLaw hd y) ∈ U ∧ (y:ℝ) ∈ V :=
    (((log_cont hd).tendsto x).eventually u).and ((continuous_subtype_val.tendsto x).eventually v)
  refine ⟨C,c,_,h,fun y hy z hz => ?_⟩
  exact J (live_spec hd y) (live_spec hd z) hy.1 hz.1 y.2.1 hz.2 (spec hd y).1.1 (spec hd z).1.1

end SparseLaw.Slope.Survival
