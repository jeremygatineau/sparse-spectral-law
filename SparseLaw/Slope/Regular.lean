module

public import SparseLaw.Slope.Compare
public import SparseLaw.Slope.Modulus
public import SparseLaw.Slope.Join
public import SparseLaw.Slope.Control

@[expose] public section


/-! # A uniform Hölder bound for positive-width radial secants -/
noncomputable section
namespace SparseLaw.Slope
open MessageLaw
open scoped NNReal

variable {d : ℝ≥0} {l u : ℝ}

theorem Box.regular (B : Box d l u) :
    ∃ c C α : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧ Control d l u B.v₀ c C α := by
  obtain ⟨D⟩ := costs B
  obtain ⟨A,K,c,ha,hk,hc,join⟩ := B.join_states
  have pv := zero_lt_one.trans_le D.hv
  have pr := B.ρp
  have pe := D.err_pos
  obtain ⟨α,M,pa,ua,pm,close⟩ := geometric_modulus B.ρp B.ρlt
    (show 0 < 1+D.V/B.ρ by positivity) (show 0 < 2*A by positivity) D.err_pos
  refine ⟨c,D.err + K*M*(1+D.V/K)^α,α,hc,by positivity,pa,?_⟩
  intro δ q t r v w hd hu hq ht hr hv hw nt nr et er ev
  obtain ⟨R₀,⟨X⟩,⟨Y⟩⟩ := join hd hu hq ht hr hv hw nt nr et er ev
  let R (x y : ℝ) := ∃ J I : Jet, X.ball.Has J ∧ Y.ball.Has I ∧
    ∃ E : ℝ, 0 ≤ E ∧ Values E J I ∧ x = E+δ ∧ y = |X.rate J - Y.rate I|
  have est : ∀ x y, R x y → y ≤ M*x^α := by
    apply close
    rintro x y ⟨J,I,hj,hi,E,he,e,rfl,rfl⟩
    obtain ⟨J',I',hj',hi',e',k⟩ := D.step hd hu X Y hj hi he e
    refine ⟨by positivity,(abs_sub _ _).trans ((add_le_add (X.bound _ hj) (Y.bound _ hi)).trans
      (by linarith only)),_,_,⟨J',I',hj',hi',_,by positivity,e',rfl,rfl⟩,?_,k⟩
    linarith only [he]
  obtain ⟨J,I,hj,hi,e,g⟩ := D.start hd hu hk X Y
  have pay := est _ _ ⟨J,I,hj,hi,_,by positivity,e,rfl,rfl⟩
  have eq : D.V/K*δ+δ = (1+D.V/K)*δ := by ring
  rw [eq,Real.mul_rpow (by positivity) hd.le] at pay
  have small : Real.sqrt δ ≤ δ^α := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hd hu ua
  exact g.trans ((add_le_add (mul_le_mul_of_nonneg_left small pe.le)
    (mul_le_mul_of_nonneg_left pay hk.le)).trans_eq (by ring))

end SparseLaw.Slope
