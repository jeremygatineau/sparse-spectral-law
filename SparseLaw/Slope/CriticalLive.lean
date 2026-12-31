module

public import SparseLaw.Slope.CriticalPath

@[expose] public section


/-! # Critical limit of the actual zero-width live laws

The stochastic inputs are always taken at strictly positive width.
The diagonal may depend on the one Stieltjes test being studied.
Compactness and uniqueness then identify the entire conditional law.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival.Critical
open Stationary Stationary.Tree PoissonLaw Slightly

variable {x : ℝ} (P : Critical x) {t : ℝ}

lemma choose_width (ht : 0 < t) (n : ℕ) :
    ∃ v ∈ Ioc 0 ((P.ε n)^3),
      |(P.ε n)⁻¹ * treeSti (P.d n) v t (P.p n) - (P.ε n)⁻¹ * (P.s n*st (P.z n) t)| < P.ε n := by
  have L := scaled_vertical (P.hd n) (P.p n) ht
  have U := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨j,h,u⟩ := ((Metric.tendsto_nhds.mp L _ (P.eps n)).and
    (U.eventually (gt_mem_nhds (pow_pos (P.eps n) 3)))).exists
  rw [Real.dist_eq] at h
  exact ⟨_,⟨by positivity,u.le⟩,h⟩

lemma transform (ht : 0 < t) : Tendsto (fun n => st (P.z n) t) atTop
    (𝓝 (∫ y, RR t y ∂fix (x-1))) := by
  choose η W H using P.choose_width ht
  have A : Approach (fun n => poisson (P.d n))
      (fun n => Stationary.Tree.inputs (P.d n) (P.p n) (η n)) P.d (fun n => (P.p n:ℝ)) P.ε η x := by
    refine ⟨inferInstance,fun n => inputs_law (zero_lt_one.trans (P.hd n)) (P.p n).2.1 (W n).1,
      P.eps,P.eps_limit,fun n => by unfold ε; ring,P.price,fun n => (W n).1,?_⟩
    refine squeeze_zero (fun n => div_nonneg (W n).1.le (sq_nonneg _)) (fun n => ?_) P.eps_limit
    rw [div_le_iff₀ (pow_pos (P.eps n) 2)]
    exact (W n).2.trans_eq (by ring)
  have V : Tendsto (fun n => (P.ε n)⁻¹ * treeSti (P.d n) (η n) t (P.p n)) atTop
      (𝓝 (2*∫ y, RR t y ∂fix (x-1))) :=
    by simpa only [treeSti,sti,RR,Rt] using A.one_message P.pos (Rt_test ht)
  have D : Tendsto (fun n => (P.ε n)⁻¹ * treeSti (P.d n) (η n) t (P.p n) -
      (P.ε n)⁻¹ * (P.s n*st (P.z n) t)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (H n).le) P.eps_limit
  have Q := (V.sub D).div P.ratio two_ne_zero
  rw [sub_zero,mul_div_cancel_left₀ _ two_ne_zero] at Q
  refine Q.congr fun n => ?_
  have a := P.spos n
  have j := P.eps n
  simp only [Pi.div_apply,sub_sub_cancel]
  field_simp

theorem live : WeakTo (fun n => compact (P.z n)) (fix (x-1)) := by
  have := (fix_fixed P.pos).prob
  intro f hf
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ρ,hρ,φ,hφ,W⟩ := weak_subseq (fun k => compact (P.z (ns k)))
  have eq : ρ = fix (x-1) := by
    apply ext_RR _ (by simp)
    intro t ht
    exact tendsto_nhds_unique (W _ (RR_cont ht))
      ((P.transform ht).comp (hns.comp hφ.tendsto_atTop))
  rw [eq] at W
  exact ⟨φ,W f hf⟩

end SparseLaw.Slope.Survival.Critical
