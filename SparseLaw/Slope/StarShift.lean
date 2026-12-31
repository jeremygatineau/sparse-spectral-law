module

public import SparseLaw.Slope.StarFatou

@[expose] public section


/-! # Shifting the shared geometric length by a deterministic amount

There is no redraw of the input. Shifting by N costs at most r₀⁻ᴺ
in measure. The choice N = floor(1/(d−1))+1 is long enough to detect
the price difference and costs at most exp(4D²) on 1 < d ≤ D.
-/
open MeasureTheory Filter Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.StarBound
open Stationary Stationary.Tree Flow Shared Slightly
local notation "E" => ENNReal.ofReal

def jumps (d : ℝ) := ⌊1/(d-1)⌋₊+1
lemma steps {d : ℝ} (h : 1 < d) :
    1 ≤ (d-1)*(jumps d:ℝ) ∧ (d-1)*(jumps d:ℝ) ≤ d := by
  have a := sub_pos.mpr h
  have k := Nat.lt_floor_add_one (1/(d-1))
  have l := Nat.floor_le (by positivity : 0 ≤ 1/(d-1))
  unfold jumps
  push_cast
  exact ⟨((div_lt_iff₀' a).mp k).le,by linarith only [((le_div_iff₀' a).mp l)]⟩

lemma shift_mass {d D s : ℝ} (h : 1 < d) (j : d ≤ D)
    (w : 0 < s) (u : s = 1-exp (-(d*s))) :
    exp (-(4*D^2)) ≤ skipProb d s ^ jumps d := by
  have a := (Agenda.root_bounds (ε := d-1) w (by simpa using u)).2
  have b := (steps h).2
  have d0 := zero_lt_one.trans h
  have T : exp (-(4*D^2)) ≤ exp (-(2*d*s)) ^ jumps d := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    have l := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) (jumps d))
    have R : s*(jumps d:ℝ) ≤ 2*d := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left R d0.le,pow_le_pow_left₀ d0.le j 2]
  refine T.trans (pow_le_pow_left₀ (exp_pos _).le ?_ _)
  rw [skipProb,show 1-s = exp (-(d*s)) by linarith,← Real.exp_nat_mul]
  push_cast
  rw [show -(2*d*s) = 2* -(d*s) by ring]
  exact le_mul_of_one_le_left (exp_pos _).le h.le

variable {d : ℝ≥0} {q : Fin 2 → Price} {s : ℝ} {A Z : ProbabilityMeasure Mark}

def shift (d : ℝ≥0) (q : Fin 2 → Price) (z : Triple Mark) :=
  (z.1,stretch d (prices q) (jumps d) z.2)

lemma mshift (d : ℝ≥0) (q : Fin 2 → Price) : Measurable (shift d q) := by
  unfold shift stretch; fun_prop

lemma shift_le {D : ℝ} (hd : 1 < (d:ℝ)) (hD : (d:ℝ) ≤ D)
    (F : StationaryAt d (prices q) A) (H : Common (I := Fin 2) s A Z) :
    E (exp (-(4*D^2))) • (three (Z : Measure Mark)).map (shift d q) ≤ three (Z : Measure Mark) := by
  have hq i : 0 < prices q i := (q i).2.1
  obtain ⟨e,_,B,_,_,J⟩ := common_length H F hd hq
  have l := (extinction_margin hd H.pos e).2.1
  have U := (shared_iff l).mpr J
  let r := E (skipProb d s)
  let M : Measure Mark := Z
  have L : r • M.map (dilation d (prices q)) ≤ M := le_trans (fun S => by rw [add_apply]; exact le_add_self) U.ge
  have W (n : ℕ) : r^n • M.map (stretch d (prices q) n) ≤ M := by
    induction n with
    | zero =>
      rw [show stretch d (prices q) 0 = id by ext; simp [stretch],Measure.map_id,pow_zero,one_smul]
    | succ n ih =>
      have b := mdil d (prices q)
      have m : Measurable (stretch d (prices q) n) := by unfold stretch; fun_prop
      have eq : stretch d (prices q) (n+1) = dilation d (prices q) ∘ stretch d (prices q) n := by
        ext; simp only [Function.comp_apply,stretch,dilation,dilate,div_eq_inv_mul,pow_succ',mul_assoc]
      rw [eq,pow_succ',← smul_smul,← Measure.map_map b m,← Measure.map_smul _ b.aemeasurable]
      apply le_trans _ L
      intro S
      rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul_right (Measure.map_mono ih b S) r
  have z : 0 ≤ skipProb d s := by unfold skipProb; positivity
  have k : E (exp (-(4*D^2))) ≤ r^(jumps d) := by
    rw [show r = E (skipProb d s) from rfl,← ENNReal.ofReal_pow z]
    exact ENNReal.ofReal_le_ofReal (shift_mass hd hD H.pos e)
  have B : E (exp (-(4*D^2))) • M.map (stretch d (prices q) (jumps d)) ≤ M := by
    apply le_trans _ (W (jumps d))
    intro S
    rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_left k _
  have Y := Measure.prod_mono (le_refl (M.prod M)) B
  rw [Measure.prod_smul_right] at Y
  have m : Measurable (stretch d (prices q) (jumps d)) := by unfold stretch; fun_prop
  change E _ • ((M.prod M).prod M).map (Prod.map id (stretch d (prices q) (jumps d))) ≤ _
  rw [← Measure.map_prod_map _ _ measurable_id m,Measure.map_id]
  exact Y

end SparseLaw.Slope.Survival.StarBound
