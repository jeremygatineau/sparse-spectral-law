module

public import SparseLaw.MessageLaw.Tight
public import SparseLaw.MessageLaw.Moment
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Uniform nondegeneracy of stationary messages inside the edge -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseLaw.MessageLaw
open Stationary Stationary.Tree

variable {d : ℝ≥0} {l u q η : ℝ}

theorem uniform_moment (hd : 1 < (d:ℝ)) (hl : 1/(d:ℝ) < l) (hu : 0 < u) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Set.Icc l u,
      (∫ w, (stationary d q η w)^k ∂poisson d) ≤ C :=
  moments hd hl hu (fun _ he => tight hd (lt_trans (by positivity) hl) hu he) k

open PoissonMoments

/-- Comparing q(V - qX) with UV² and cancelling the common input mean. -/
private lemma second_lower {p : Inputs Env} (L : Law (poisson d) d q η p)
    (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    q*(1-q) ≤ ((∫ w, p.X q w ∂poisson d) + η)^2 +
      (∫ w, p.X q w ^ 2 ∂poisson d)/d := by
  have V := L.moments hd hq he
  have U := Mean.mk (L.copies.integrable_iff.mpr V.one.int) (L.copies.integral_eq.trans V.one.eq)
  have P := U.mul V.two (L.independent.comp (φ := id) (ψ := fun t => t^2)
    measurable_id (by fun_prop))
  have X : Mean (poisson d) (p.X q) _ := ⟨by simpa using L.power hq he 1, rfl⟩
  have H := ((V.one.sub (X.scale q)).scale q).le P (by
    filter_upwards [L.positive he] with w ⟨a,b⟩
    have e := (div_mul_cancel₀ (p.V w) (show q+p.U w*p.V w ≠ 0 by positivity))
    change p.X q w * _ = _ at e
    have g : q * p.X q w ≤ p.V w := by
      have x : 0 < p.X q w := div_pos b (by positivity)
      linarith only [e, mul_pos x (mul_pos a b)]
    linarith only [congrArg (q * ·) e, mul_le_mul_of_nonneg_left g (mul_pos a b).le])
  apply le_of_mul_le_mul_left _ (add_pos (L.mean_pos hq he) he)
  linarith only [H, mul_pos (sq_pos_of_pos hq) he]

/-- The third moment controls the contribution of large messages to the second. -/
private lemma truncate_second {p : Inputs Env} (L : Law (poisson d) d q η p)
    (hq : 0 < q) (he : 0 < η) (R : ℝ) :
    R * (∫ w, p.X q w ^ 2 ∂poisson d) ≤ (∫ w, p.X q w ^ 3 ∂poisson d) +
      R^2 * (∫ w, p.X q w ∂poisson d) := by
  have X : Mean (poisson d) (p.X q) _ := ⟨by simpa using L.power hq he 1, rfl⟩
  refine ((Mean.mk (L.power hq he 2) rfl).scale R).le
    ((Mean.mk (L.power hq he 3) rfl).add (X.scale (R^2))) ?_
  filter_upwards [L.nonneg] with w h
  nlinarith only [mul_nonneg h (sq_nonneg (p.X q w - R)), pow_nonneg h 3,
    mul_nonneg (sq_nonneg R) h]

theorem lower_mean (hd : 1 < (d:ℝ)) (hl : 1/(d:ℝ) < l) (hu : 0 < u) (hu' : u < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Set.Icc l u, c ≤ mean d q η := by
  have pd := zero_lt_one.trans hd
  have pl := lt_trans (by positivity) hl
  have A := mul_pos pl (sub_pos.mpr hu')
  obtain ⟨C,hC,H⟩ := uniform_moment hd hl hu 3
  obtain ⟨R,hR⟩ := exists_gt (C/(l*(1-u)))
  have pr : 0 < R := lt_trans (by positivity) hR
  have gap := sub_pos.mpr ((div_lt_iff₀ A).mp hR)
  let c := min (1/2 : ℝ) ((R*(l*(1-u))-C)/(2*R+R^2))
  have pc : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨c,pc,?_⟩
  filter_upwards [H,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds pc)] with η h (he : 0 < η)
      (ec : η < c) q hq
  have pq := pl.trans_le hq.1
  have L := inputs_law pd pq he
  have E := stationary_eq pd pq he
  have T := h q hq
  have E3 : (fun w => stationary d q η w ^ 3) =ᵐ[poisson d]
      fun w => (inputs d q η).X q w ^ 3 := E.mono fun _ e => congrArg (· ^ 3) e
  rw [integral_congr_ae E3] at T
  rw [← stationary_mean pd pq he, integral_congr_ae E]
  by_contra! small
  have m := L.mean_pos pq he
  have half : c ≤ 1/2 := min_le_left _ _
  have b := add_pos m he
  have b1 : (∫ w, (inputs d q η).X q w ∂poisson d) + η ≤ 1 := by linarith
  have b2 := (mul_le_of_le_one_right b.le b1).trans_lt (add_lt_add small ec)
  rw [← sq] at b2
  have v := second_lower L pd pq he
  have v' := mul_le_mul hq.1 (sub_le_sub_left hq.2 1) (sub_pos.mpr hu').le pq.le
  have nn : 0 ≤ ∫ w, (inputs d q η).X q w ^ 2 ∂poisson d :=
    integral_nonneg fun w => sq_nonneg _
  have top := v'.trans (v.trans (add_le_add b2.le (div_le_self nn hd.le)))
  have lim := (le_div_iff₀ (show 0 < 2*R+R^2 by positivity)).mp
    (show c ≤ (R*(l*(1-u))-C)/(2*R+R^2) from min_le_right _ _)
  linarith only [lim, mul_le_mul_of_nonneg_left top pr.le, truncate_second L pq he R,
    T, mul_lt_mul_of_pos_left small (sq_pos_of_pos pr)]

/-- A fixed fraction of the messages stay above a fixed positive threshold. -/
theorem sizable (hd : 1 < (d:ℝ)) (hl : 1/(d:ℝ) < l) (hu : 0 < u) (hu' : u < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Set.Icc l u,
      c ≤ (poisson d).real {w | c < stationary d q η w} := by
  have pd := zero_lt_one.trans hd
  have pl := lt_trans (by positivity) hl
  obtain ⟨m,pm,M⟩ := lower_mean hd hl hu hu'
  obtain ⟨C,pC,H⟩ := uniform_moment hd hl hu 2
  obtain ⟨R,hR⟩ := exists_gt (C/m)
  have pr : 0 < R := lt_trans (by positivity) hR
  have gap := sub_pos.mpr ((div_lt_iff₀ pm).mp hR)
  let c := (R*m-C)/(R+R^2)
  have pc : 0 < c := by unfold c; positivity
  have eq : c*(R+R^2) = R*m-C := div_mul_cancel₀ _ (by positivity)
  refine ⟨c,pc,?_⟩
  filter_upwards [H,M,self_mem_nhdsWithin] with η h a (he : 0 < η) q hq
  have pq := pl.trans_le hq.1
  have L := inputs_law pd pq he
  have E := stationary_eq pd pq he
  let x := stationary d q η
  let s := {w | c < x w}
  have ms : MeasurableSet s := measurableSet_lt measurable_const (stationary_spec pd pq he).1
  have I : Mean (poisson d) (s.indicator fun _ => (1:ℝ)) ((poisson d).real s) :=
    ⟨(integrable_const _).indicator ms, integral_indicator_one ms⟩
  have K : Mean (poisson d) (fun _ => c) c := ⟨integrable_const _, by simp⟩
  have X : Mean (poisson d) x (mean d q η) := by
    refine ⟨Integrable.congr ?_ E.symm, stationary_mean pd pq he⟩
    simpa using L.power pq he 1
  have X2 : Integrable (fun w => x w ^ 2) (poisson d) :=
    (L.power pq he 2).congr (E.symm.mono fun _ e => congrArg (· ^ 2) e)
  have B := (X.scale R).le (((K.scale R).add (Mean.mk X2 rfl)).add (I.scale (R^2))) (by
    filter_upwards with w
    by_cases hw : w ∈ s
    · rw [indicator_of_mem hw]
      nlinarith only [sq_nonneg (x w - R), sq_nonneg (x w), sq_nonneg R, mul_pos pr pc]
    · rw [indicator_of_notMem hw]
      have small : x w ≤ c := le_of_not_gt hw
      linarith only [mul_le_mul_of_nonneg_left small pr.le, sq_nonneg (x w)])
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pr)
  change R^2*c ≤ R^2*(poisson d).real s
  have top : (∫ w, x w ^ 2 ∂poisson d) ≤ C := h q hq
  linarith only [B, eq, top, mul_le_mul_of_nonneg_left (a q hq) pr.le]

end SparseLaw.MessageLaw
