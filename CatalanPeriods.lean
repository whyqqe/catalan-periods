import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Catalan's constant and the period orbit bound

Hanyong Wang, 2026.

This file proves a conditional theorem. The external inputs are displayed in
`Realization` and `OrbitBound`. The power series and the algebraic and dyadic
arguments below do not require a theory of motives in Lean.
-/

noncomputable section
namespace CatalanPeriods
open scoped Real
open Complex

/-- Index zero in `dilogI` contributes zero by the field convention in Lean. -/
def dilogI : ℂ := ∑' n : ℕ, I ^ n / (n : ℂ) ^ 2

def term (n : ℕ) : ℝ := (-1 : ℝ)^n / (2 * (n : ℝ) + 1)^2

def catalan : ℝ := ∑' n : ℕ, term n

def tate : ℂ := (2 * (π : ℂ) * I)^2

private theorem even_inj : Function.Injective (fun n : ℕ => 2*n) := by
  intro m n h
  dsimp at h
  omega

private theorem odd_inj : Function.Injective (fun n : ℕ => 2*n+1) := by
  intro m n h
  dsimp at h
  omega

theorem term_summable : Summable term := by
  have h := (hasSum_zeta_two.summable.comp_injective odd_inj).alternating
  apply h.congr
  intro n
  simp [term, div_eq_mul_inv]

theorem catalan_pos : 0 < catalan := by
  have he := term_summable.comp_injective even_inj
  have ho := term_summable.comp_injective odd_inj
  have heo := HasSum.even_add_odd (f := term) he.hasSum ho.hasSum
  have pos (n : ℕ) : 0 < term (2*n) + term (2*n+1) := by
    simp only [term, pow_add, pow_mul, neg_sq, one_pow, pow_one,
      one_mul, neg_div, ← sub_eq_add_neg, sub_pos]
    push_cast
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  unfold catalan
  rw [heo.tsum_eq, ← (he.hasSum.add ho.hasSum).tsum_eq]
  exact (he.add ho).tsum_pos (fun n => (pos n).le) 0 (pos 0)

private theorem alternating_zeta :
    HasSum (fun n : ℕ => (-1 : ℝ)^n / (n : ℝ)^2) (-(π^2)/12) := by
  let z := fun n : ℕ => (1 : ℝ) / (n : ℝ)^2
  have he : HasSum (fun n => z (2*n)) (π^2 / 6 / 4) := by
    apply (hasSum_zeta_two.div_const 4).congr_fun
    intro n
    simp only [z, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    ring
  have ho := hasSum_zeta_two.summable.comp_injective odd_inj
  have ht := (HasSum.even_add_odd (f := z) he ho.hasSum).unique hasSum_zeta_two
  have e : HasSum (fun n : ℕ => (-1 : ℝ)^(2*n) / ((2*n : ℕ) : ℝ)^2)
      (π^2 / 6 / 4) := by
    apply he.congr_fun
    intro n
    simp [pow_mul, z]
  have d := ho.hasSum.neg
  have h := HasSum.even_add_odd (f := fun n : ℕ => (-1:ℝ)^n / (n:ℝ)^2) e
    (d.congr_fun (by intro n; simp [pow_add, pow_mul, div_eq_mul_inv]))
  convert h using 1
  linarith

theorem tate_eq : tate = -4 * (π : ℂ)^2 := by
  unfold tate
  rw [mul_pow, I_sq]
  ring

theorem tate_ne : tate ≠ 0 := by
  rw [tate_eq]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero))

theorem dilogI_eq : dilogI = tate / 192 + I * (catalan : ℂ) := by
  let f := fun n : ℕ => I^n / (n : ℂ)^2
  have he : HasSum (fun n => f (2*n)) (tate / 192) := by
    have h := (Complex.hasSum_ofReal.mpr alternating_zeta).div_const 4
    rw [show tate/192 = ((↑(-(π^2)/12 : ℝ) : ℂ) / 4) by
      rw [tate_eq]; push_cast; ring]
    apply h.congr_fun
    intro n
    simp only [f, pow_mul, I_sq]
    push_cast
    rw [mul_pow]
    ring
  have ho : HasSum (fun n => f (2*n+1)) (I * (catalan : ℂ)) := by
    apply ((Complex.hasSum_ofReal.mpr term_summable.hasSum).mul_left I).congr_fun
    intro n
    simp only [f, term, pow_add, pow_mul, I_sq]
    push_cast
    ring
  exact (HasSum.even_add_odd (f := f) he ho).tsum_eq

/-- A rational splitting of the top Hodge line is impossible. -/
theorem no_rational_slope : ¬ ∃ q : ℚ, dilogI = q * tate := by
  rintro ⟨q, h⟩
  rw [dilogI_eq, tate_eq] at h
  have hi := congrArg Complex.im h
  simp [Complex.div_ofNat_im, sq] at hi
  exact catalan_pos.ne' hi

/-! ## The arithmetic part of the argument -/

/-- Coordinates of a group of matrices with rows (1,u) and (0,t). -/
structure Action (Γ : Type) [Group Γ] where
  u : Γ → ℚ_[2]
  t : Γ →* ℚ_[2]
  mul : ∀ g h, u (g*h) = u h + u g * t h

variable {Γ : Type} [Group Γ]

def Split (A : Action Γ) : Prop := ∃ v, ∀ g, A.u g = v * (A.t g - 1)

def Dense (A : Action Γ) : Prop :=
  ∀ P : MvPolynomial (Fin 2) ℚ_[2],
    (∀ g, MvPolynomial.eval ![A.u g, A.t g] P = 0) → P = 0

/-- The arithmetic realization interface. An integral extension is measured by
one free coordinate. A vanishing reduction is expressed by a norm bound.
The paper constructs these data outside Lean. -/
structure Realization (A : Action Γ) (L D : ℂ) where
  coordinate : ℤ
  hodge : coordinate = 0 → ∃ q : ℚ, L = q * D
  cyclotomic : (Set.range A.t).Infinite
  reduction : ∀ (k a : ℕ) (v : ℚ_[2]), ‖v‖ ≤ 1 →
    (∀ g, ‖(2:ℚ_[2])^k * A.u g - v * (A.t g - 1)‖ ≤ (1/2 : ℝ)^a) →
    (2:ℤ)^a ∣ (2:ℤ)^k * coordinate

private theorem clear_denominator (v : ℚ_[2]) :
    ∃ k : ℕ, ‖(2:ℚ_[2])^k * v‖ ≤ 1 := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv]⟩
  have hp : ‖(2:ℚ_[2])‖ < 1 := by simpa using (Padic.norm_p_lt_one (p := 2))
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (norm_pos_iff.mpr hv)) hp
  refine ⟨k, ?_⟩
  rw [norm_mul, norm_pow]
  rw [← one_div] at hk
  exact ((lt_div_iff₀ (norm_pos_iff.mpr hv)).mp hk).le

theorem nonsplit {A : Action Γ} {L D : ℂ} (R : Realization A L D)
    (hs : ¬ ∃ q : ℚ, L = q * D) : ¬ Split A := by
  rintro ⟨v,hv⟩
  obtain ⟨k,hk⟩ := clear_denominator v
  have hn : (2:ℤ)^k * R.coordinate ≠ 0 :=
    mul_ne_zero (by positivity) (mt R.hodge hs)
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt ((2:ℤ)^k * R.coordinate).natAbs
    (show (1:ℕ) < 2 by decide)
  have hd := R.reduction k a _ hk (by
    intro g
    rw [hv, ← mul_assoc, sub_self, norm_zero]
    positivity)
  exact (not_le.mpr ha) (by simpa using Int.natAbs_le_of_dvd_ne_zero hd hn)

theorem exists_translation (A : Action Γ) (hi : (Set.range A.t).Infinite)
    (hs : ¬ Split A) : ∃ g, A.t g = 1 ∧ A.u g ≠ 0 := by
  by_contra! h
  obtain ⟨g,hg⟩ : ∃ g, A.t g ≠ 1 := by
    by_contra! hc
    apply hi
    apply (Set.finite_singleton (1 : ℚ_[2])).subset
    rintro _ ⟨x,rfl⟩
    exact hc x
  apply hs
  refine ⟨A.u g / (A.t g - 1), fun x => ?_⟩
  have he : A.t (g*x) = A.t (x*g) := by simp [mul_comm]
  let k := g*x*(x*g)⁻¹
  have hk : A.t k = 1 := by
    unfold k
    rw [map_mul, he, ← map_mul, mul_inv_cancel, map_one]
  have hu : A.u (g*x) = A.u (x*g) := by
    calc
      _ = A.u (k*(x*g)) := by unfold k; rw [mul_assoc (g*x) (x*g)⁻¹ (x*g), inv_mul_cancel, mul_one]
      _ = _ := by rw [A.mul, h k hk, zero_mul, add_zero]
  rw [A.mul, A.mul] at hu
  field_simp [sub_ne_zero.mpr hg]
  linear_combination -hu

private theorem line_lemma {F : Type} [Field F] (P : MvPolynomial (Fin 2) F)
    (b : F) (S : Set F) (hi : S.Infinite)
    (hz : ∀ x ∈ S, MvPolynomial.eval ![x,b] P = 0) :
    ∀ x, MvPolynomial.eval ![x,b] P = 0 := by
  let e := MvPolynomial.eval₂Hom (Polynomial.C : F →+* Polynomial F)
    ![Polynomial.X, Polynomial.C b]
  have hev (x : F) : (e P).eval x = MvPolynomial.eval ![x,b] P := by
    clear hz
    induction P using MvPolynomial.induction_on with
    | C a => simp [e]
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X]
      fin_cases i <;> simp [e]
  have he : e P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hi.mono
    intro x hx
    exact (hev x).trans (hz x hx)
  intro x
  rw [← hev, he, Polynomial.eval_zero]

theorem dense_of_nonsplit (A : Action Γ) (hi : (Set.range A.t).Infinite)
    (hs : ¬ Split A) : Dense A := by
  obtain ⟨g,hg,hne⟩ := exists_translation A hi hs
  intro P hP
  have line (y : Γ) (x : ℚ_[2]) : MvPolynomial.eval ![x,A.t y] P = 0 := by
    let f := fun n : ℕ => A.u y + n * A.u g
    have hf : Function.Injective f := by
      intro n m h
      exact Nat.cast_injective (mul_right_cancel₀ hne (add_left_cancel h))
    apply line_lemma P (A.t y) (Set.range f) (Set.infinite_range_of_injective hf) _ x
    rintro _ ⟨n,rfl⟩
    have hn : A.u (y*g^n) = f n := by
      induction n with
      | zero => simp [f]
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, A.mul, hg, ih]
        simp only [f, Nat.cast_succ]
        ring
    simpa only [hn, map_mul, map_pow, hg, one_pow, mul_one] using hP (y*g^n)
  apply MvPolynomial.funext_set (fun _ => Set.range A.t) (fun _ => hi)
  intro x hx
  obtain ⟨y,hy⟩ := hx 1 (Set.mem_univ _)
  have eq : x = ![x 0, A.t y] := by
    funext i
    fin_cases i <;> simp [hy]
  rw [map_zero, eq]
  exact line y _

/-! ## A period relation on the affine orbit, and descent to the two real numbers -/

abbrev Alg := ↥(algebraicClosure ℚ ℂ)

/-- The specialization of the external period orbit statement needed here.
It is explicitly conditional on density of the dyadic action. -/
def OrbitBound (A : Action Γ) (L D : ℂ) : Prop :=
  Dense A → ∀ P : MvPolynomial (Fin 2) Alg,
    MvPolynomial.aeval ![L,D] P = 0 →
    ∀ u t : ℂ, t ≠ 0 → MvPolynomial.aeval ![L+u*D,t*D] P = 0

theorem independent_periods {A : Action Γ} {L D : ℂ} (hD : D ≠ 0)
    (h : OrbitBound A L D) (hd : Dense A) : AlgebraicIndependent Alg ![L,D] := by
  rw [algebraicIndependent_iff]
  intro P hP
  apply MvPolynomial.map_injective (algebraMap Alg ℂ) (algebraMap Alg ℂ).injective
  rw [map_zero]
  apply MvPolynomial.funext_set (fun _ => ({0}ᶜ : Set ℂ))
    (fun _ => (Set.finite_singleton (0:ℂ)).infinite_compl)
  intro x hx
  rw [map_zero, ← MvPolynomial.eval₂_eq_eval_map]
  have hx1 : x 1 ≠ 0 := hx 1 (Set.mem_univ _)
  have he := h hd P hP ((x 0 - L) / D) (x 1 / D) (div_ne_zero hx1 hD)
  have eq : ![L+(x 0-L)/D*D,x 1/D*D] = x := by
    funext i
    fin_cases i <;> simp [div_mul_cancel₀ _ hD]
  rw [eq] at he
  exact he

/-- An independent n-tuple in an algebra generated by n elements forces
the generators to be independent. -/
theorem generators {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}
    (x y : Fin n → ℂ) (hy : AlgebraicIndependent F y)
    (hm : ∀ i, y i ∈ Algebra.adjoin F (Set.range x)) :
    AlgebraicIndependent F x := by
  let S := Algebra.adjoin F (Set.range x)
  let u : Fin n → S := fun i => ⟨x i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let v : Fin n → S := fun i => ⟨y i,hm i⟩
  have hv : AlgebraicIndependent F v := AlgebraicIndependent.of_comp S.val hy
  have htop : Algebra.adjoin F (Set.range u) = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [← Algebra.adjoin_image, ← Set.range_comp, Algebra.map_top]
    exact (Subalgebra.range_val S).symm
  have : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range u)) S := by
    constructor
    intro z
    have hz : z ∈ Algebra.adjoin F (Set.range u) := by rw [htop]; trivial
    exact isAlgebraic_algebraMap (⟨z,hz⟩ : Algebra.adjoin F (Set.range u))
  have hu := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite
    F u hv.cardinalMk_le_trdeg).1
  exact hu.map' (f := S.val) Subtype.val_injective

theorem independent_of_periods (h : AlgebraicIndependent Alg ![dilogI,tate]) :
    AlgebraicIndependent Alg ![(catalan : ℂ),(π : ℂ)] := by
  let x := ![(catalan : ℂ),(π : ℂ)]
  let S := Algebra.adjoin Alg (Set.range x)
  have hc : (catalan : ℂ) ∈ S := Algebra.subset_adjoin (Set.mem_range_self (f := x) 0)
  have hp : (π : ℂ) ∈ S := Algebra.subset_adjoin (Set.mem_range_self (f := x) 1)
  have hi : I ∈ S := by
    have hI : I ∈ algebraicClosure ℚ ℂ := by
      apply mem_algebraicClosure_iff.mpr
      apply IsAlgebraic.of_pow (n := 2) (by decide)
      rw [I_sq]
      exact isAlgebraic_one.neg
    exact S.algebraMap_mem (⟨I, hI⟩ : Alg)
  have ht : tate ∈ S := S.pow_mem (S.mul_mem (S.mul_mem (by
    simp) hp) hi) 2
  have hn : (192:ℂ)⁻¹ ∈ S := by
    simpa only [map_inv₀, map_ofNat] using S.algebraMap_mem ((192:Alg)⁻¹)
  apply generators x _ h
  intro i
  fin_cases i
  · change dilogI ∈ S
    rw [dilogI_eq, div_eq_mul_inv]
    exact S.add_mem (S.mul_mem ht hn) (S.mul_mem hi hc)
  · exact ht

theorem independent {A : Action Γ} (R : Realization A dilogI tate)
    (orbit : OrbitBound A dilogI tate) :
    AlgebraicIndependent Alg ![(catalan : ℂ),(π : ℂ)] :=
  independent_of_periods (independent_periods tate_ne orbit
    (dense_of_nonsplit A R.cyclotomic (nonsplit R no_rational_slope)))

theorem independent_real {A : Action Γ} (R : Realization A dilogI tate)
    (orbit : OrbitBound A dilogI tate) :
    AlgebraicIndependent ℚ ![catalan,π] := by
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have he : (IsScalarTower.toAlgHom ℚ ℝ ℂ) ∘ ![catalan,π] =
      ![(catalan : ℂ),(π : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact (independent R orbit).restrictScalars (algebraMap ℚ Alg).injective

theorem transcendental_catalan {A : Action Γ} (R : Realization A dilogI tate)
    (orbit : OrbitBound A dilogI tate) : Transcendental ℚ catalan :=
  (independent_real R orbit).transcendental 0

end CatalanPeriods

#print axioms CatalanPeriods.catalan_pos
#print axioms CatalanPeriods.dilogI_eq
#print axioms CatalanPeriods.nonsplit
#print axioms CatalanPeriods.dense_of_nonsplit
#print axioms CatalanPeriods.independent
#print axioms CatalanPeriods.independent_real
#print axioms CatalanPeriods.transcendental_catalan
