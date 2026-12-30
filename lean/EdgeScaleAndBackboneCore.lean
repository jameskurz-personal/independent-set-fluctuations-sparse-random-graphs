module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# Finite Edge-Scale Covariance, Backbone Pivotal Core, and Fixed-Degree Analytic Identities

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Kernel-verified finite graph-level probability and exact analytic core theorems for
`paper/paper.tex`:
1. **Theorem 1.1 Finite Graph Core (`G(n, p)` on `SimpleGraph (Fin n)`):**
   - Exact expectation, variance, covariance, linear-projection variance expansion
     `Var(X + c E) = Var(X) + 2 c Cov(X, E) + c^2 Var(E)`, and reverse triangle inequality
     for standard deviations.
   - Exact edge-count moments `E[E] = C(n, 2) p` and `Var(E) = C(n, 2) p (1 - p)`.
   - Exact Margulis-Russo / edge-covariance identity `Cov(f, E) = p (1 - p) (d/dp) E_p[f]`
     for every finite observable `f : SimpleGraph (Fin n) -> ℝ`.
   - Exact pivotal-edge deletion characterization and **Lemma 5.1(a) / eq. (26) & eq. (28)**:
     `(d/dp) E_p[alpha(G)] = -B_n(p) / (1 - p)` (for `p != 1`) and
     `Cov_p(alpha(G), E) = -p * B_n(p) <= 0` where `B_n(p) = E_p[C(K(G), 2)]` counts compulsory
     (backbone) vertex pairs.
   - Exact algebraic lower bound `-d` on the backbone interpolation integrand from
     **Lemma 5.1(b) / eq. (25)** (`eq:superadd`).
2. **Theorem 1.4(a)-(d) Analytic Core:**
   - Unconditional exact Poisson falling-factorial moments `E[(M)_r] = Lambda^r` (as `tsum`),
     and exact degree-2 Charlier polynomial `h(M) = (M - Lambda)^2 - M` identities:
     `E[h(M)] = 0`, `E[M h(M)] = 0`, `E[h(M)^2] = 2 Lambda^2`, and
     `Var(E - d M) = (Lambda d / 2)(1 - d / Lambda) + d^2 / 2` (**Theorem 1.4(a)**).
   - Exact Cauchy-Schwarz backbone variance lower bound `x^2 + (2/d) y^2 >= 2 I^2 / (d + 2)`
     (**Theorem 1.4(b), eq. (38)**) and quadratic inversion `m <= a_m(d)` (**Theorem 1.4(c)**).
   - Exact Lambert-W strict monotonicity, uniqueness of `w * exp w = s` and `w = exp(-s w)`
     on `[0, infinity)`, and the exact ODE `w'(s) = -w(s)^2 / (1 + s w(s))` with
     `(d/ds)(s w + s^2 w^2 / 2) = w` (**Theorem 1.4(d)**).
   - Exact Lebesgue interval-integral identity
     `(1 / (d/2)^2) * int_{d/2}^d (2 log s / s) ds = (8 log 2 log d - 4 (log 2)^2) / d^2`
     (**Theorem 1.4(d), eq. (41)**).

**Scope boundary:** All large-`N` / large-`d` asymptotic estimates (coarse geometry, batch
deletion, admissible-set weighted second moment, shared-star derivative upper bound `8`,
sequential CLT, fixed-edge sandwich, Poisson-size projection, logarithmic-density-one
extraction, and the numerical crossover `d_* approx 19.367227`) remain paper-only and are NOT
formalized here.
-/

@[expose] public section

namespace SparseIS.EdgeScaleAndBackboneCore

open Finset SimpleGraph
open scoped BigOperators Classical

/-! ## 1. Exact Finite Boolean-Cube & `G(n, p)` Expectations, Derivatives, and Variance -/

section BooleanCube

variable {α : Type*} [DecidableEq α]

/-- Exact Bernoulli product weight `p^|E| * (1 - p)^(|S| - |E|)` on subsets `E ⊆ S`. -/
def bernoulliWeight (S : Finset α) (p : ℝ) (E : Finset α) : ℝ :=
  p ^ E.card * (1 - p) ^ (S.card - E.card)

/-- Expectation of `f` under i.i.d. `Bernoulli(p)` coordinates indexed by `S`. -/
def powersetExp (S : Finset α) (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ E ∈ S.powerset, bernoulliWeight S p E * f E

omit [DecidableEq α] in
theorem bernoulliWeight_nonneg {S E : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ bernoulliWeight S p E := by
  unfold bernoulliWeight
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

theorem powersetExp_insert {S : Finset α} {e : α} (he : e ∉ S) (p : ℝ) (f : Finset α → ℝ) :
    powersetExp (insert e S) p f =
      (1 - p) * powersetExp S p f + p * powersetExp S p (fun E => f (insert e E)) := by
  unfold powersetExp
  have hdisj : Disjoint S.powerset (S.powerset.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro A hA hAimg
    rcases Finset.mem_image.mp hAimg with ⟨B, _, rfl⟩
    exact he (Finset.mem_powerset.mp hA (Finset.mem_insert_self e B))
  rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image]
  · rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun E hE => ?_
      have hcard : E.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hE)
      have hsub : (insert e S).card - E.card = (S.card - E.card) + 1 := by
        rw [Finset.card_insert_of_notMem he]; omega
      unfold bernoulliWeight
      rw [hsub, pow_succ]
      ring
    · refine Finset.sum_congr rfl fun E hE => ?_
      have hES : E ⊆ S := Finset.mem_powerset.mp hE
      have heE : e ∉ E := fun h => he (hES h)
      have hsub : (insert e S).card - (insert e E).card = S.card - E.card := by
        rw [Finset.card_insert_of_notMem he, Finset.card_insert_of_notMem heE]; omega
      unfold bernoulliWeight
      rw [hsub, Finset.card_insert_of_notMem heE, pow_succ]
      ring
  · intro A hA B hB hab
    have heA : e ∉ A := fun h => he (Finset.mem_powerset.mp hA h)
    have heB : e ∉ B := fun h => he (Finset.mem_powerset.mp hB h)
    rw [← Finset.erase_insert heA, ← Finset.erase_insert heB, hab]

theorem powersetExp_const_one (S : Finset α) (p : ℝ) :
    powersetExp S p (fun _ => 1) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [powersetExp, bernoulliWeight]
  | insert e S he ih =>
    rw [powersetExp_insert he, ih]
    ring

theorem powersetExp_card (S : Finset α) (p : ℝ) :
    powersetExp S p (fun E => (E.card : ℝ)) = (S.card : ℝ) * p := by
  induction S using Finset.induction_on with
  | empty => simp [powersetExp, bernoulliWeight]
  | insert e S he ih =>
    rw [powersetExp_insert he, ih]
    have hshift :
        powersetExp S p (fun E => ((insert e E).card : ℝ)) =
          powersetExp S p (fun E => (E.card : ℝ)) + powersetExp S p (fun _ => 1) := by
      unfold powersetExp
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun E hE => ?_
      have heE : e ∉ E := fun h => he (Finset.mem_powerset.mp hE h)
      dsimp only
      rw [Finset.card_insert_of_notMem heE]
      push_cast
      ring
    rw [hshift, ih, powersetExp_const_one, Finset.card_insert_of_notMem he]
    push_cast
    ring

theorem powersetExp_card_sq (S : Finset α) (p : ℝ) :
    powersetExp S p (fun E => ((E.card : ℝ) ^ 2)) =
      (S.card : ℝ) * p * (1 - p) + ((S.card : ℝ) * p) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [powersetExp, bernoulliWeight]
  | insert e S he ih =>
    rw [powersetExp_insert he, ih]
    have hshift :
        powersetExp S p (fun E => (((insert e E).card : ℝ) ^ 2)) =
          powersetExp S p (fun E => ((E.card : ℝ) ^ 2)) +
          2 * powersetExp S p (fun E => (E.card : ℝ)) +
          powersetExp S p (fun _ => 1) := by
      unfold powersetExp
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun E hE => ?_
      have heE : e ∉ E := fun h => he (Finset.mem_powerset.mp hE h)
      dsimp only
      rw [Finset.card_insert_of_notMem heE]
      push_cast
      ring
    rw [hshift, ih, powersetExp_card, powersetExp_const_one, Finset.card_insert_of_notMem he]
    push_cast
    ring

/-- Exact finite-cube Margulis-Russo differentiation formula: for every `f : Finset α → ℝ`
and every `p : ℝ`, `(d/dp) E_p[f] = sum_{e ∈ S} E_p[f(E ∪ {e}) - f(E)]` over `E ⊆ S \ {e}`. -/
theorem hasDerivAt_powersetExp (S : Finset α) (f : Finset α → ℝ) (p : ℝ) :
    HasDerivAt (fun x => powersetExp S x f)
      (∑ e ∈ S, powersetExp (S.erase e) p (fun E => f (insert e E) - f E)) p := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have hfun : (fun x => powersetExp (∅ : Finset α) x f) = fun _ => f ∅ := by
      ext x; simp [powersetExp, bernoulliWeight]
    rw [hfun]
    simpa using hasDerivAt_const p (f ∅)
  | insert a S ha ih =>
    have hfun : (fun x => powersetExp (insert a S) x f) =
        fun x => (1 - x) * powersetExp S x f +
          x * powersetExp S x (fun E => f (insert a E)) := by
      ext x; exact powersetExp_insert ha x f
    rw [hfun]
    have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
    have hd2 := ih f
    have hd3 := ih (fun E => f (insert a E))
    have hprod1 := hd1.fun_mul hd2
    have hprod2 := (hasDerivAt_id' p).fun_mul hd3
    have hsum := hprod1.fun_add hprod2
    convert hsum using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have htail :
        ∑ e ∈ S, powersetExp ((insert a S).erase e) p (fun E => f (insert e E) - f E) =
          (1 - p) * (∑ e ∈ S, powersetExp (S.erase e) p (fun E => f (insert e E) - f E)) +
          p * (∑ e ∈ S, powersetExp (S.erase e) p
            (fun E => f (insert a (insert e E)) - f (insert a E))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      have hae : a ≠ e := fun h => ha (h ▸ he)
      have ha_not : a ∉ S.erase e := fun h => ha (Finset.mem_of_mem_erase h)
      have herase : (insert a S).erase e = insert a (S.erase e) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxe, rfl | hxS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxe, hxS⟩
        · rintro (rfl | ⟨hxe, hxS⟩)
          · exact ⟨hae, Or.inl rfl⟩
          · exact ⟨hxe, Or.inr hxS⟩
      rw [herase, powersetExp_insert ha_not]
      congr 2
      unfold powersetExp
      refine Finset.sum_congr rfl fun E _ => ?_
      dsimp only
      rw [Finset.insert_comm e a E]
    have hhead :
        powersetExp S p (fun E => f (insert a E) - f E) =
          powersetExp S p (fun E => f (insert a E)) - powersetExp S p f := by
      unfold powersetExp
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun E _ => by ring
    rw [htail, hhead]
    ring

end BooleanCube

section GnpCore

/-- All non-diagonal unordered vertex pairs in `Fin n` (edges of `K_n`). -/
noncomputable def edgePairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

theorem mem_edgePairs_iff {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ edgePairs n ↔ ¬ e.IsDiag := by
  simp [edgePairs]

theorem edgeFinset_subset_edgePairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeFinset ⊆ edgePairs n := by
  intro e he
  exact mem_edgePairs_iff.mpr (G.not_isDiag_of_mem_edgeFinset he)

theorem card_edgePairs (n : ℕ) : (edgePairs n).card = n.choose 2 := by
  simpa [edgePairs] using (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n))

/-- Construct a `SimpleGraph (Fin n)` from a `Finset` of unordered pairs. -/
def graphOfFinset {n : ℕ} (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))

theorem edgeFinset_graphOfFinset {n : ℕ} {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) :
    (graphOfFinset E).edgeFinset = E := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, graphOfFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
    Finset.mem_coe]
  exact ⟨fun h => h.1, fun he => ⟨he, mem_edgePairs_iff.mp (hE he)⟩⟩

theorem graphOfFinset_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphOfFinset G.edgeFinset = G := by
  simp [graphOfFinset, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]

/-- Equivalence between `SimpleGraph (Fin n)` and subsets of `edgePairs n`. -/
noncomputable def simpleGraphEquivPowerset (n : ℕ) :
    SimpleGraph (Fin n) ≃ {E : Finset (Sym2 (Fin n)) // E ∈ (edgePairs n).powerset} where
  toFun G := ⟨G.edgeFinset, Finset.mem_powerset.mpr (edgeFinset_subset_edgePairs G)⟩
  invFun E := graphOfFinset E.1
  left_inv G := graphOfFinset_edgeFinset G
  right_inv E := Subtype.ext (edgeFinset_graphOfFinset (Finset.mem_powerset.mp E.2))

theorem sum_simpleGraph_eq_sum_powerset {n : ℕ} (f : SimpleGraph (Fin n) → ℝ) :
    ∑ G : SimpleGraph (Fin n), f G =
      ∑ E ∈ (edgePairs n).powerset, f (graphOfFinset E) := by
  rw [← Finset.sum_attach (edgePairs n).powerset]
  refine Fintype.sum_equiv (simpleGraphEquivPowerset n) _ _ fun G => ?_
  simp [simpleGraphEquivPowerset, graphOfFinset_edgeFinset]

/-- Exact `G(n, p)` probability weight on `SimpleGraph (Fin n)`. -/
noncomputable def gnpWeight (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  p ^ G.edgeFinset.card * (1 - p) ^ (n.choose 2 - G.edgeFinset.card)

/-- Exact `G(n, p)` expectation of an observable `f : SimpleGraph (Fin n) → ℝ`. -/
noncomputable def gnpExp (n : ℕ) (p : ℝ) (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  ∑ G : SimpleGraph (Fin n), gnpWeight n p G * f G

/-- Exact `G(n, p)` covariance `Cov_p(X, Y)`. -/
noncomputable def gnpCov (n : ℕ) (p : ℝ) (X Y : SimpleGraph (Fin n) → ℝ) : ℝ :=
  gnpExp n p (fun G => (X G - gnpExp n p X) * (Y G - gnpExp n p Y))

/-- Exact `G(n, p)` variance `Var_p(X)`. -/
noncomputable def gnpVar (n : ℕ) (p : ℝ) (X : SimpleGraph (Fin n) → ℝ) : ℝ :=
  gnpCov n p X X

/-- Edge count `E(G) = |E(G)|` cast to `ℝ`. -/
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  (G.edgeFinset.card : ℝ)

theorem gnpWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : SimpleGraph (Fin n)) :
    0 ≤ gnpWeight n p G :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

theorem gnpExp_eq_powersetExp (n : ℕ) (p : ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    gnpExp n p f = powersetExp (edgePairs n) p (fun E => f (graphOfFinset E)) := by
  unfold gnpExp powersetExp
  rw [sum_simpleGraph_eq_sum_powerset]
  refine Finset.sum_congr rfl fun E hE => ?_
  have hsub := Finset.mem_powerset.mp hE
  unfold gnpWeight bernoulliWeight
  rw [edgeFinset_graphOfFinset hsub, card_edgePairs]

theorem gnpExp_const_one (n : ℕ) (p : ℝ) :
    gnpExp n p (fun _ => 1) = 1 := by
  rw [gnpExp_eq_powersetExp, powersetExp_const_one]

theorem gnpExp_const (n : ℕ) (p c : ℝ) :
    gnpExp n p (fun _ => c) = c := by
  have h : gnpExp n p (fun _ => c) = c * gnpExp n p (fun _ => 1) := by
    unfold gnpExp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun G _ => by ring
  rw [h, gnpExp_const_one, mul_one]

theorem gnpExp_add (n : ℕ) (p : ℝ) (X Y : SimpleGraph (Fin n) → ℝ) :
    gnpExp n p (fun G => X G + Y G) = gnpExp n p X + gnpExp n p Y := by
  unfold gnpExp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun G _ => by ring

theorem gnpExp_const_mul (n : ℕ) (p c : ℝ) (X : SimpleGraph (Fin n) → ℝ) :
    gnpExp n p (fun G => c * X G) = c * gnpExp n p X := by
  unfold gnpExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun G _ => by ring

theorem gnpVar_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X : SimpleGraph (Fin n) → ℝ) :
    0 ≤ gnpVar n p X := by
  unfold gnpVar gnpCov gnpExp
  exact Finset.sum_nonneg fun G _ =>
    mul_nonneg (gnpWeight_nonneg hp0 hp1 G) (mul_self_nonneg _)

theorem gnpCov_eq_sub_mul (n : ℕ) (p : ℝ) (X Y : SimpleGraph (Fin n) → ℝ) :
    gnpCov n p X Y = gnpExp n p (fun G => X G * Y G) - gnpExp n p X * gnpExp n p Y := by
  unfold gnpCov
  have hexp :
      (fun G => (X G - gnpExp n p X) * (Y G - gnpExp n p Y)) =
        fun G => (X G * Y G + (-gnpExp n p Y) * X G) +
          ((-gnpExp n p X) * Y G + gnpExp n p X * gnpExp n p Y) := by
    ext G; ring
  rw [hexp, gnpExp_add, gnpExp_add, gnpExp_add, gnpExp_const_mul, gnpExp_const_mul, gnpExp_const]
  ring

/-- Exact finite variance projection identity:
`Var(X + c Y) = Var(X) + 2 c Cov(X, Y) + c^2 Var(Y)`. -/
theorem gnpVar_linear_comb (n : ℕ) (p c : ℝ) (X Y : SimpleGraph (Fin n) → ℝ) :
    gnpVar n p (fun G => X G + c * Y G) =
      gnpVar n p X + 2 * c * gnpCov n p X Y + c ^ 2 * gnpVar n p Y := by
  unfold gnpVar gnpCov
  have hmean : gnpExp n p (fun G => X G + c * Y G) = gnpExp n p X + c * gnpExp n p Y := by
    rw [gnpExp_add, gnpExp_const_mul]
  rw [hmean]
  have hexp :
      (fun G => (X G + c * Y G - (gnpExp n p X + c * gnpExp n p Y)) *
          (X G + c * Y G - (gnpExp n p X + c * gnpExp n p Y))) =
        fun G => ((X G - gnpExp n p X) * (X G - gnpExp n p X) +
          (2 * c) * ((X G - gnpExp n p X) * (Y G - gnpExp n p Y))) +
          c ^ 2 * ((Y G - gnpExp n p Y) * (Y G - gnpExp n p Y)) := by
    ext G; ring
  rw [hexp, gnpExp_add, gnpExp_add, gnpExp_const_mul, gnpExp_const_mul]

/-- Reverse triangle inequality for standard deviations (used in Section 5.2 of `paper.tex`):
`|sqrt(Var(X)) - |c| sqrt(Var(Y))| <= sqrt(Var(X + c Y))`. -/
theorem gnpSD_reverse_triangle {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : ℝ) (X Y : SimpleGraph (Fin n) → ℝ) :
    |Real.sqrt (gnpVar n p X) - |c| * Real.sqrt (gnpVar n p Y)| ≤
      Real.sqrt (gnpVar n p (fun G => X G + c * Y G)) := by
  have hVX : 0 ≤ gnpVar n p X := gnpVar_nonneg hp0 hp1 X
  have hVY : 0 ≤ gnpVar n p Y := gnpVar_nonneg hp0 hp1 Y
  have hVXY : 0 ≤ gnpVar n p (fun G => X G + c * Y G) := gnpVar_nonneg hp0 hp1 _
  have hCS : (gnpCov n p X Y) ^ 2 ≤ gnpVar n p X * gnpVar n p Y := by
    have hquad : ∀ t : ℝ, 0 ≤ gnpVar n p X + 2 * t * gnpCov n p X Y + t ^ 2 * gnpVar n p Y := by
      intro t
      rw [← gnpVar_linear_comb]
      exact gnpVar_nonneg hp0 hp1 _
    by_cases hY0 : gnpVar n p Y = 0
    · have hlin : ∀ t : ℝ, 0 ≤ gnpVar n p X + 2 * t * gnpCov n p X Y := by
        intro t; simpa [hY0] using hquad t
      have hcov0 : gnpCov n p X Y = 0 := by
        by_contra hne
        have hbad := hlin (-(gnpVar n p X + 1) / (2 * gnpCov n p X Y))
        have hcancel : 2 * (-(gnpVar n p X + 1) / (2 * gnpCov n p X Y)) * gnpCov n p X Y =
            -(gnpVar n p X + 1) := by field_simp
        linarith
      simp [hcov0, hY0]
    · have hYpos : 0 < gnpVar n p Y := lt_of_le_of_ne hVY (Ne.symm hY0)
      have hmin := hquad (-(gnpCov n p X Y) / gnpVar n p Y)
      have hmul : 0 ≤ gnpVar n p Y * (gnpVar n p X +
          2 * (-(gnpCov n p X Y) / gnpVar n p Y) * gnpCov n p X Y +
          (-(gnpCov n p X Y) / gnpVar n p Y) ^ 2 * gnpVar n p Y) :=
        mul_nonneg hVY hmin
      have hsimp : gnpVar n p Y * (gnpVar n p X +
          2 * (-(gnpCov n p X Y) / gnpVar n p Y) * gnpCov n p X Y +
          (-(gnpCov n p X Y) / gnpVar n p Y) ^ 2 * gnpVar n p Y) =
          gnpVar n p X * gnpVar n p Y - (gnpCov n p X Y) ^ 2 := by
        field_simp
        ring
      linarith
  have hcov_abs : |gnpCov n p X Y| ≤ Real.sqrt (gnpVar n p X) * Real.sqrt (gnpVar n p Y) := by
    have hsq : |gnpCov n p X Y| ^ 2 ≤ (Real.sqrt (gnpVar n p X) * Real.sqrt (gnpVar n p Y)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hVX, Real.sq_sqrt hVY]
      exact hCS
    have hnonneg : 0 ≤ Real.sqrt (gnpVar n p X) * Real.sqrt (gnpVar n p Y) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [abs_nonneg (gnpCov n p X Y)]
  have hmain : (Real.sqrt (gnpVar n p X) - |c| * Real.sqrt (gnpVar n p Y)) ^ 2 ≤
      gnpVar n p (fun G => X G + c * Y G) := by
    rw [gnpVar_linear_comb]
    have hsq1 : (Real.sqrt (gnpVar n p X) - |c| * Real.sqrt (gnpVar n p Y)) ^ 2 =
        gnpVar n p X - 2 * |c| * (Real.sqrt (gnpVar n p X) * Real.sqrt (gnpVar n p Y)) +
          c ^ 2 * gnpVar n p Y := by
      have : (|c| * Real.sqrt (gnpVar n p Y)) ^ 2 = c ^ 2 * gnpVar n p Y := by
        rw [mul_pow, sq_abs, Real.sq_sqrt hVY]
      nlinarith [Real.sq_sqrt hVX]
    have hcc : -(c * gnpCov n p X Y) ≤ |c| * |gnpCov n p X Y| := by
      calc -(c * gnpCov n p X Y) ≤ |-(c * gnpCov n p X Y)| := le_abs_self _
        _ = |c * gnpCov n p X Y| := abs_neg _
        _ = |c| * |gnpCov n p X Y| := abs_mul _ _
    have hcc2 : |c| * |gnpCov n p X Y| ≤
        |c| * (Real.sqrt (gnpVar n p X) * Real.sqrt (gnpVar n p Y)) :=
      mul_le_mul_of_nonneg_left hcov_abs (abs_nonneg c)
    linarith
  have hsq2 : |Real.sqrt (gnpVar n p X) - |c| * Real.sqrt (gnpVar n p Y)| ^ 2 ≤
      (Real.sqrt (gnpVar n p (fun G => X G + c * Y G))) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt hVXY]
    exact hmain
  nlinarith [abs_nonneg (Real.sqrt (gnpVar n p X) - |c| * Real.sqrt (gnpVar n p Y)),
    Real.sqrt_nonneg (gnpVar n p (fun G => X G + c * Y G))]

/-- Exact mean of the edge count `E[|E(G)|] = C(n, 2) p`. -/
theorem gnpExp_edgeCount (n : ℕ) (p : ℝ) :
    gnpExp n p edgeCount = (n.choose 2 : ℝ) * p := by
  rw [gnpExp_eq_powersetExp]
  have hcongr :
      powersetExp (edgePairs n) p (fun E => edgeCount (graphOfFinset E)) =
        powersetExp (edgePairs n) p (fun E => (E.card : ℝ)) := by
    unfold powersetExp
    refine Finset.sum_congr rfl fun E hE => ?_
    simp [edgeCount, edgeFinset_graphOfFinset (Finset.mem_powerset.mp hE)]
  rw [hcongr, powersetExp_card, card_edgePairs]

/-- Exact variance of the edge count `Var(|E(G)|) = C(n, 2) p (1 - p)` (eq. (28)). -/
theorem gnpVar_edgeCount (n : ℕ) (p : ℝ) :
    gnpVar n p edgeCount = (n.choose 2 : ℝ) * p * (1 - p) := by
  rw [gnpVar, gnpCov_eq_sub_mul, gnpExp_edgeCount, gnpExp_eq_powersetExp]
  have hcongr :
      powersetExp (edgePairs n) p (fun E => edgeCount (graphOfFinset E) * edgeCount (graphOfFinset E)) =
        powersetExp (edgePairs n) p (fun E => ((E.card : ℝ) ^ 2)) := by
    unfold powersetExp
    refine Finset.sum_congr rfl fun E hE => ?_
    simp [edgeCount, edgeFinset_graphOfFinset (Finset.mem_powerset.mp hE), sq]
  rw [hcongr, powersetExp_card_sq, card_edgePairs]
  ring

/-- Exact derivative of a single graph weight `gnpWeight n x G`, multiplied by `x (1 - x)`. -/
theorem hasDerivAt_gnpWeight_mul (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) :
    ∃ w' : ℝ, HasDerivAt (fun x => gnpWeight n x G) w' p ∧
      p * (1 - p) * w' = (edgeCount G - (n.choose 2 : ℝ) * p) * gnpWeight n p G := by
  set k := G.edgeFinset.card
  set m := n.choose 2 - k
  have hkm : k + m = n.choose 2 := by
    have hle : k ≤ n.choose 2 := by
      simpa using SimpleGraph.card_edgeFinset_le_card_choose_two (G := G)
    omega
  have hd1 : HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * p ^ (k - 1)) p :=
    hasDerivAt_pow k p
  have hd2 : HasDerivAt (fun x : ℝ => (1 - x) ^ m)
      ((m : ℝ) * (1 - p) ^ (m - 1) * (-1)) p := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
    exact (hasDerivAt_pow m (1 - p)).comp p hsub
  have hd := hd1.mul hd2
  refine ⟨(k : ℝ) * p ^ (k - 1) * (1 - p) ^ m + p ^ k * ((m : ℝ) * (1 - p) ^ (m - 1) * (-1)),
    hd, ?_⟩
  have hpk : p * ((k : ℝ) * p ^ (k - 1)) = (k : ℝ) * p ^ k := by
    cases k with
    | zero => simp
    | succ k' => simp [pow_succ]; ring
  have hqm : (1 - p) * ((m : ℝ) * (1 - p) ^ (m - 1)) = (m : ℝ) * (1 - p) ^ m := by
    cases m with
    | zero => simp
    | succ m' => simp [pow_succ]; ring
  have hkmR : (k : ℝ) + (m : ℝ) = (n.choose 2 : ℝ) := by exact_mod_cast hkm
  unfold gnpWeight edgeCount
  calc p * (1 - p) * ((k : ℝ) * p ^ (k - 1) * (1 - p) ^ m +
          p ^ k * ((m : ℝ) * (1 - p) ^ (m - 1) * (-1)))
      = (1 - p) * (p * ((k : ℝ) * p ^ (k - 1))) * (1 - p) ^ m -
          p * p ^ k * ((1 - p) * ((m : ℝ) * (1 - p) ^ (m - 1))) := by ring
    _ = (1 - p) * ((k : ℝ) * p ^ k) * (1 - p) ^ m -
          p * p ^ k * ((m : ℝ) * (1 - p) ^ m) := by rw [hpk, hqm]
    _ = ((k : ℝ) - ((k : ℝ) + (m : ℝ)) * p) * (p ^ k * (1 - p) ^ m) := by ring
    _ = ((k : ℝ) - (n.choose 2 : ℝ) * p) * (p ^ k * (1 - p) ^ m) := by rw [hkmR]

/-- **Exact Edge-Covariance / Margulis-Russo Identity** (`paper.tex`, Section 5.2 & 6.1):
For every finite observable `f : SimpleGraph (Fin n) → ℝ` and every `p : ℝ`,
`Cov_p(f, E) = p * (1 - p) * deriv (fun x => E_x[f]) p`. -/
theorem gnpCov_edgeCount_eq_deriv (n : ℕ) (p : ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    gnpCov n p f edgeCount = p * (1 - p) * deriv (fun x => gnpExp n x f) p := by
  have hchoose := fun G : SimpleGraph (Fin n) => hasDerivAt_gnpWeight_mul n p G
  choose w' hw' hmul using hchoose
  have hderiv : HasDerivAt (fun x => gnpExp n x f)
      (∑ G : SimpleGraph (Fin n), w' G * f G) p := by
    unfold gnpExp
    simpa using HasDerivAt.fun_sum (u := (Finset.univ : Finset (SimpleGraph (Fin n))))
      (fun G _ => (hw' G).mul_const (f G))
  rw [hderiv.deriv, Finset.mul_sum]
  rw [gnpCov_eq_sub_mul, gnpExp_edgeCount]
  have h1 :
      ∑ G : SimpleGraph (Fin n), p * (1 - p) * (w' G * f G) =
        ∑ G : SimpleGraph (Fin n), (edgeCount G - (n.choose 2 : ℝ) * p) *
          (gnpWeight n p G * f G) := by
    refine Finset.sum_congr rfl fun G _ => ?_
    calc p * (1 - p) * (w' G * f G)
        = (p * (1 - p) * w' G) * f G := by ring
      _ = ((edgeCount G - (n.choose 2 : ℝ) * p) * gnpWeight n p G) * f G := by rw [hmul G]
      _ = (edgeCount G - (n.choose 2 : ℝ) * p) * (gnpWeight n p G * f G) := by ring
  rw [h1]
  unfold gnpExp
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun G _ => by ring

end GnpCore

/-! ## 2. Pivotal-Edge Deletion, Compulsory Backbone, and `Cov(alpha, E) = -p B_n(p)` -/

section BackboneCore

/-- A vertex `v` is compulsory (in the backbone) of `G` if it belongs to every maximum
independent set of `G`. -/
def isCompulsory {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∀ S : Finset (Fin n), G.IsMaximumIndepSet S → v ∈ S

/-- Number `K(G)` of compulsory vertices of `G`. -/
noncomputable def backboneCard {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter (isCompulsory G)).card

/-- Compulsory-pair expectation `B_n(p) := E_p[C(K(G), 2)]` from `paper.tex`, Section 5.1. -/
noncomputable def compulsoryPairsExp (n : ℕ) (p : ℝ) : ℝ :=
  gnpExp n p (fun G => (((backboneCard G).choose 2 : ℕ) : ℝ))

/-- Adjacent vertices cannot both be compulsory in `G`. -/
theorem not_both_compulsory_of_adj {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (huv : G.Adj u v) : ¬ (isCompulsory G u ∧ isCompulsory G v) := by
  rintro ⟨hu, hv⟩
  obtain ⟨S, hS⟩ := G.maximumIndepSet_exists
  exact hS.1 (hu S hS) (hv S hS) huv.ne huv

/-- Exact deterministic pivotal-edge deletion characterization (`paper.tex`, Lemma 5.1(a)):
adding a non-edge `e = s(u, v)` reduces `alpha(G)` by `1` iff both `u` and `v` are compulsory
in `G`, and by `0` otherwise. -/
theorem indepNum_add_edge_eq {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (huv : u ≠ v) (hnot : ¬ G.Adj u v) :
    (G ⊔ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 (Fin n)))).indepNum +
      (if isCompulsory G u ∧ isCompulsory G v then 1 else 0) = G.indepNum := by
  set G' := G ⊔ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 (Fin n)))
  have hleG : G ≤ G' := le_sup_left
  have hG'_le : G'.indepNum ≤ G.indepNum := by
    obtain ⟨S, hS⟩ := G'.exists_isNIndepSet_indepNum
    have hind : G.IsIndepSet (S : Set (Fin n)) := by
      intro x hx y hy hxy hadj
      exact hS.1 hx hy hxy (hleG hadj)
    rw [← hS.2]
    exact hind.card_le_indepNum
  have hadj_iff : ∀ x y : Fin n, G'.Adj x y ↔ G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    intro x y
    simp only [G', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
      Sym2.eq_iff]
    constructor
    · rintro (h | ⟨h1 | h2, _⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩
  split_ifs with hcomp
  · rcases hcomp with ⟨hu, hv⟩
    have hlt : G'.indepNum < G.indepNum := by
      by_contra hge
      have heq : G'.indepNum = G.indepNum := by omega
      obtain ⟨S, hS⟩ := G'.exists_isNIndepSet_indepNum
      have hindG : G.IsIndepSet (S : Set (Fin n)) := by
        intro x hx y hy hxy hadj
        exact hS.1 hx hy hxy (hleG hadj)
      have hmax : G.IsMaximumIndepSet S := by
        refine ⟨hindG, fun T hT => ?_⟩
        rw [hS.2, heq]
        exact hT.card_le_indepNum
      have huS : u ∈ S := hu S hmax
      have hvS : v ∈ S := hv S hmax
      exact hS.1 huS hvS huv ((hadj_iff u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hge_sub : G.indepNum ≤ G'.indepNum + 1 := by
      obtain ⟨S, hS⟩ := G.maximumIndepSet_exists
      have hcardS : S.card = G.indepNum := SimpleGraph.maximumIndepSet_card_eq_indepNum S hS
      have huS : u ∈ S := hu S hS
      have hind' : G'.IsIndepSet ((S.erase u : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy hadj'
        have hx' := Finset.mem_erase.mp hx
        have hy' := Finset.mem_erase.mp hy
        rcases (hadj_iff x y).mp hadj' with hGadj | ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hS.1 hx'.2 hy'.2 hxy hGadj
        · exact hx'.1 rfl
        · exact hy'.1 rfl
      have hle := hind'.card_le_indepNum
      have hcard_er : (S.erase u).card + 1 = S.card := Finset.card_erase_add_one huS
      omega
    omega
  · have hge : G.indepNum ≤ G'.indepNum := by
      have hex : ∃ S : Finset (Fin n), G.IsMaximumIndepSet S ∧ (u ∉ S ∨ v ∉ S) := by
        by_contra hall
        push Not at hall
        exact hcomp ⟨fun S hS => (hall S hS).1, fun S hS => (hall S hS).2⟩
      rcases hex with ⟨S, hS, huv_out⟩
      have hind' : G'.IsIndepSet (S : Set (Fin n)) := by
        intro x hx y hy hxy hadj'
        rcases (hadj_iff x y).mp hadj' with hGadj | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hS.1 hx hy hxy hGadj
        · rcases huv_out with hu' | hv'
          · exact hu' hx
          · exact hv' hy
        · rcases huv_out with hu' | hv'
          · exact hu' hy
          · exact hv' hx
      rw [← SimpleGraph.maximumIndepSet_card_eq_indepNum S hS]
      exact hind'.card_le_indepNum
    omega

/-- Indicator for a non-diagonal pair `e ∈ edgePairs n` having both endpoints compulsory in `G`. -/
def pairBothCompulsory {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : Prop :=
  Sym2.lift ⟨fun u v => u ≠ v ∧ isCompulsory G u ∧ isCompulsory G v,
    fun _ _ => propext ⟨fun ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩,
      fun ⟨h, hv, hu⟩ => ⟨h.symm, hu, hv⟩⟩⟩ e

/-- The number of unordered pairs in `edgePairs n` with both endpoints compulsory equals
`C(K(G), 2)`. -/
theorem card_pairBothCompulsory_eq (n : ℕ) (G : SimpleGraph (Fin n)) :
    ((edgePairs n).filter (pairBothCompulsory G)).card = (backboneCard G).choose 2 := by
  let K := Finset.univ.filter (isCompulsory G)
  have hcardK : K.card = backboneCard G := rfl
  rw [← hcardK, ← Finset.card_powersetCard 2 K]
  refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heP, hbc⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      induction e using Sym2.ind with
      | _ u v =>
        simp only [pairBothCompulsory, Sym2.lift_mk] at hbc
        simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc.2.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc.2.2⟩
    · induction e using Sym2.ind with
      | _ u v =>
        simp only [pairBothCompulsory, Sym2.lift_mk] at hbc
        simpa [Sym2.toFinset_mk_eq] using Finset.card_pair hbc.1
  · intro e₁ he₁ e₂ he₂ hEq
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have h1 : ({u₁, v₁} : Finset (Fin n)) = {u₂, v₂} := by
          simpa [Sym2.toFinset_mk_eq] using hEq
        have hu₁ : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := h1 ▸ by simp
        have hv₁ : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) := h1 ▸ by simp
        have hne₁ : u₁ ≠ v₁ := by
          have := (Finset.mem_filter.mp he₁).2
          simpa [pairBothCompulsory] using this.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁
        rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
        · exact absurd rfl hne₁
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne₁
  · intro s hs
    rcases Finset.mem_powersetCard.mp hs with ⟨hsK, hscard⟩
    rcases Finset.card_eq_two.mp hscard with ⟨u, v, huv, rfl⟩
    refine ⟨s(u, v), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_edgePairs_iff]
      simpa using huv
    · simp only [pairBothCompulsory, Sym2.lift_mk]
      exact ⟨huv, (Finset.mem_filter.mp (hsK (by simp))).2,
        (Finset.mem_filter.mp (hsK (by simp))).2⟩
    · simp [Sym2.toFinset_mk_eq]

/-- **Lemma 5.1(a) / eq. (26)** (`eq:f-deriv-BN`): Exact derivative of `E_p[alpha(G(n, p))]`
multiplied by `(1 - p)` equals `-B_n(p)` for all `p : ℝ`. -/
theorem one_sub_mul_deriv_gnpExp_indepNum (n : ℕ) (p : ℝ) :
    (1 - p) * deriv (fun x => gnpExp n x (fun G => (G.indepNum : ℝ))) p =
      -compulsoryPairsExp n p := by
  have hfun : (fun x => gnpExp n x (fun G => (G.indepNum : ℝ))) =
      fun x => powersetExp (edgePairs n) x (fun E => ((graphOfFinset E).indepNum : ℝ)) := by
    ext x; exact gnpExp_eq_powersetExp n x _
  rw [hfun, (hasDerivAt_powersetExp (edgePairs n) _ p).deriv, Finset.mul_sum]
  have hterm : ∀ e ∈ edgePairs n,
      (1 - p) * powersetExp ((edgePairs n).erase e) p
          (fun E => (((graphOfFinset (insert e E)).indepNum : ℝ) -
            ((graphOfFinset E).indepNum : ℝ))) =
        -powersetExp (edgePairs n) p
          (fun E => if pairBothCompulsory (graphOfFinset E) e then (1 : ℝ) else 0) := by
    intro e he
    have he_not : e ∉ (edgePairs n).erase e := Finset.notMem_erase e (edgePairs n)
    have hins : insert e ((edgePairs n).erase e) = edgePairs n := Finset.insert_erase he
    conv_rhs => rw [← hins]
    rw [powersetExp_insert he_not]
    have hzero : powersetExp ((edgePairs n).erase e) p
        (fun E => if pairBothCompulsory (graphOfFinset (insert e E)) e then (1 : ℝ) else 0) = 0 := by
      unfold powersetExp
      refine Finset.sum_eq_zero fun E hE => ?_
      have hsub : insert e E ⊆ edgePairs n := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxE
        · exact he
        · exact Finset.mem_of_mem_erase (Finset.mem_powerset.mp hE hxE)
      have he_mem : e ∈ (graphOfFinset (insert e E)).edgeFinset := by
        rw [edgeFinset_graphOfFinset hsub]
        exact Finset.mem_insert_self e E
      have hnot : ¬ pairBothCompulsory (graphOfFinset (insert e E)) e := by
        induction e using Sym2.ind with
        | _ u v =>
          simp only [pairBothCompulsory, Sym2.lift_mk]
          rintro ⟨_, hu, hv⟩
          have hadj : (graphOfFinset (insert s(u, v) E)).Adj u v :=
            (SimpleGraph.mem_edgeFinset).mp he_mem
          exact not_both_compulsory_of_adj _ hadj ⟨hu, hv⟩
      simp [hnot]
    rw [hzero, mul_zero, add_zero, ← mul_neg]
    congr 1
    unfold powersetExp
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun E hE => ?_
    have hEsub : E ⊆ (edgePairs n).erase e := Finset.mem_powerset.mp hE
    have hEpairs : E ⊆ edgePairs n := hEsub.trans (Finset.erase_subset e (edgePairs n))
    have heE : e ∉ E := fun h => he_not (hEsub h)
    have hgraph_sup : graphOfFinset (insert e E) =
        graphOfFinset E ⊔ SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin n))) := by
      unfold graphOfFinset
      rw [Finset.coe_insert, Set.insert_eq, SimpleGraph.fromEdgeSet_union, sup_comm]
    have hdiff : ((graphOfFinset (insert e E)).indepNum : ℝ) - ((graphOfFinset E).indepNum : ℝ) =
        -(if pairBothCompulsory (graphOfFinset E) e then (1 : ℝ) else 0) := by
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [mem_edgePairs_iff] using he
        have hnotadj : ¬ (graphOfFinset E).Adj u v := by
          intro hadj
          have hmem : s(u, v) ∈ (graphOfFinset E).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
          rw [edgeFinset_graphOfFinset hEpairs] at hmem
          exact heE hmem
        have hnat := indepNum_add_edge_eq (graphOfFinset E) huv hnotadj
        have hnatR :
            (((graphOfFinset E ⊔ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 (Fin n)))).indepNum : ℕ) : ℝ) +
              (((if isCompulsory (graphOfFinset E) u ∧ isCompulsory (graphOfFinset E) v then 1 else 0 : ℕ) : ℝ)) =
            ((graphOfFinset E).indepNum : ℝ) := by
          exact_mod_cast hnat
        rw [hgraph_sup]
        simp only [pairBothCompulsory, Sym2.lift_mk]
        by_cases hc : isCompulsory (graphOfFinset E) u ∧ isCompulsory (graphOfFinset E) v
        · simp [hc, huv] at hnatR ⊢; linarith
        · simp [hc] at hnatR ⊢; rw [hnatR]; ring
    dsimp only
    rw [hdiff]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  congr 1
  unfold compulsoryPairsExp
  rw [gnpExp_eq_powersetExp]
  unfold powersetExp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E hE => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hsum_ind :
      ∑ e ∈ edgePairs n, (if pairBothCompulsory (graphOfFinset E) e then (1 : ℝ) else 0) =
        (((edgePairs n).filter (pairBothCompulsory (graphOfFinset E))).card : ℝ) := by
    simp [Finset.sum_boole]
  rw [hsum_ind, card_pairBothCompulsory_eq]

/-- **Lemma 5.1(a) / eq. (26)** (`eq:f-deriv-BN`) in explicit `HasDerivAt` form for `p != 1`:
`(d/dp) E_p[alpha(G(n, p))] = -B_n(p) / (1 - p)`. -/
theorem hasDerivAt_gnpExp_indepNum (n : ℕ) {p : ℝ} (hp : p ≠ 1) :
    HasDerivAt (fun x => gnpExp n x (fun G => (G.indepNum : ℝ)))
      (-compulsoryPairsExp n p / (1 - p)) p := by
  have hfun : (fun x => gnpExp n x (fun G => (G.indepNum : ℝ))) =
      fun x => powersetExp (edgePairs n) x (fun E => ((graphOfFinset E).indepNum : ℝ)) := by
    ext x; exact gnpExp_eq_powersetExp n x _
  have hdiff : DifferentiableAt ℝ (fun x => gnpExp n x (fun G => (G.indepNum : ℝ))) p := by
    rw [hfun]
    exact (hasDerivAt_powersetExp (edgePairs n) _ p).differentiableAt
  have hval := one_sub_mul_deriv_gnpExp_indepNum n p
  have h1p : (1 - p) ≠ 0 := sub_ne_zero.mpr hp.symm
  have hderiv_eq : deriv (fun x => gnpExp n x (fun G => (G.indepNum : ℝ))) p =
      -compulsoryPairsExp n p / (1 - p) := by
    field_simp
    linarith
  rw [← hderiv_eq]
  exact hdiff.hasDerivAt

/-- **Theorem 1.1 Finite Core / eq. (28)** (`eq:exact-cov`):
Exact edge-covariance identity `Cov_p(alpha(G(n, p)), E_n) = -p * B_n(p)` for all `p : ℝ`. -/
theorem gnpCov_indepNum_edgeCount (n : ℕ) (p : ℝ) :
    gnpCov n p (fun G => (G.indepNum : ℝ)) edgeCount = -p * compulsoryPairsExp n p := by
  rw [gnpCov_edgeCount_eq_deriv]
  calc p * (1 - p) * deriv (fun x => gnpExp n x (fun G => (G.indepNum : ℝ))) p
      = p * ((1 - p) * deriv (fun x => gnpExp n x (fun G => (G.indepNum : ℝ))) p) := by ring
    _ = p * (-compulsoryPairsExp n p) := by rw [one_sub_mul_deriv_gnpExp_indepNum]
    _ = -p * compulsoryPairsExp n p := by ring

/-- Non-positivity of the edge covariance `Cov_p(alpha(G(n, p)), E_n) <= 0` for `p ∈ [0, 1]`. -/
theorem gnpCov_indepNum_edgeCount_nonpos {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gnpCov n p (fun G => (G.indepNum : ℝ)) edgeCount ≤ 0 := by
  rw [gnpCov_indepNum_edgeCount]
  have hB : 0 ≤ compulsoryPairsExp n p := by
    unfold compulsoryPairsExp gnpExp
    exact Finset.sum_nonneg fun G _ =>
      mul_nonneg (gnpWeight_nonneg hp0 hp1 G) (Nat.cast_nonneg _)
  nlinarith

/-- Algebraic core of **Lemma 5.1(b) / eq. (25)** (`eq:superadd`, backbone superadditivity):
the deterministic interpolation integrand is bounded below by `-d`. -/
theorem backbone_interpolation_integrand_ge_neg_d
    {d n m p11 p22 p12 K1 K2 : ℝ}
    (hd : 0 ≤ d) (hn : 0 < n) (hm : 0 < m)
    (hp11_le : p11 ≤ 1 / 2) (hp22_le : p22 ≤ 1 / 2)
    (hp12_le1 : p12 ≤ p11) (hp12_le2 : p12 ≤ p22)
    (hK1_le : K1 ≤ n) (hK2_le : K2 ≤ m) :
    (d * n * m / (2 * (n + m))) *
        (K1 * (K1 - 1) / (n ^ 2 * (1 - p11)) +
         K2 * (K2 - 1) / (m ^ 2 * (1 - p22)) -
         2 * K1 * K2 / (n * m * (1 - p12))) ≥ -d := by
  have h1p11 : 1 / 2 ≤ 1 - p11 := by linarith
  have h1p22 : 1 / 2 ≤ 1 - p22 := by linarith
  have h1p11_pos : 0 < 1 - p11 := by linarith
  have h1p22_pos : 0 < 1 - p22 := by linarith
  have h1p12_ge1 : 1 - p11 ≤ 1 - p12 := by linarith
  have h1p12_ge2 : 1 - p22 ≤ 1 - p12 := by linarith
  have h1p12_pos : 0 < 1 - p12 := by linarith
  have hinv1 : 1 / (1 - p12) ≤ 1 / (1 - p11) := one_div_le_one_div_of_le h1p11_pos h1p12_ge1
  have hinv2 : 1 / (1 - p12) ≤ 1 / (1 - p22) := one_div_le_one_div_of_le h1p22_pos h1p12_ge2
  have hinv1_le2 : 1 / (1 - p11) ≤ 2 := by
    rw [div_le_iff₀ h1p11_pos]; linarith
  have hinv2_le2 : 1 / (1 - p22) ≤ 2 := by
    rw [div_le_iff₀ h1p22_pos]; linarith
  have hquad1 : K1 ^ 2 / (n ^ 2 * (1 - p12)) ≤ K1 ^ 2 / (n ^ 2 * (1 - p11)) := by
    have hnonneg : 0 ≤ K1 ^ 2 / n ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    calc K1 ^ 2 / (n ^ 2 * (1 - p12))
        = (K1 ^ 2 / n ^ 2) * (1 / (1 - p12)) := by field_simp
      _ ≤ (K1 ^ 2 / n ^ 2) * (1 / (1 - p11)) := mul_le_mul_of_nonneg_left hinv1 hnonneg
      _ = K1 ^ 2 / (n ^ 2 * (1 - p11)) := by field_simp
  have hquad2 : K2 ^ 2 / (m ^ 2 * (1 - p12)) ≤ K2 ^ 2 / (m ^ 2 * (1 - p22)) := by
    have hnonneg : 0 ≤ K2 ^ 2 / m ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    calc K2 ^ 2 / (m ^ 2 * (1 - p12))
        = (K2 ^ 2 / m ^ 2) * (1 / (1 - p12)) := by field_simp
      _ ≤ (K2 ^ 2 / m ^ 2) * (1 / (1 - p22)) := mul_le_mul_of_nonneg_left hinv2 hnonneg
      _ = K2 ^ 2 / (m ^ 2 * (1 - p22)) := by field_simp
  have hsq_nonneg : 0 ≤ (K1 / n - K2 / m) ^ 2 / (1 - p12) :=
    div_nonneg (sq_nonneg _) h1p12_pos.le
  have hsq_eq : (K1 / n - K2 / m) ^ 2 / (1 - p12) =
      K1 ^ 2 / (n ^ 2 * (1 - p12)) + K2 ^ 2 / (m ^ 2 * (1 - p12)) -
        2 * K1 * K2 / (n * m * (1 - p12)) := by
    field_simp
    ring
  have hdiag1 : K1 / (n ^ 2 * (1 - p11)) ≤ 2 / n := by
    have h1 : K1 / n ^ 2 ≤ 1 / n := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hn) hn]
      nlinarith
    calc K1 / (n ^ 2 * (1 - p11))
        = (K1 / n ^ 2) * (1 / (1 - p11)) := by field_simp
      _ ≤ (1 / n) * 2 := mul_le_mul h1 hinv1_le2 (by positivity) (by positivity)
      _ = 2 / n := by ring
  have hdiag2 : K2 / (m ^ 2 * (1 - p22)) ≤ 2 / m := by
    have h2 : K2 / m ^ 2 ≤ 1 / m := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hm) hm]
      nlinarith
    calc K2 / (m ^ 2 * (1 - p22))
        = (K2 / m ^ 2) * (1 / (1 - p22)) := by field_simp
      _ ≤ (1 / m) * 2 := mul_le_mul h2 hinv2_le2 (by positivity) (by positivity)
      _ = 2 / m := by ring
  have hinner :
      -(2 / n + 2 / m) ≤
        K1 * (K1 - 1) / (n ^ 2 * (1 - p11)) +
        K2 * (K2 - 1) / (m ^ 2 * (1 - p22)) -
        2 * K1 * K2 / (n * m * (1 - p12)) := by
    have hsplit1 : K1 * (K1 - 1) / (n ^ 2 * (1 - p11)) =
        K1 ^ 2 / (n ^ 2 * (1 - p11)) - K1 / (n ^ 2 * (1 - p11)) := by ring
    have hsplit2 : K2 * (K2 - 1) / (m ^ 2 * (1 - p22)) =
        K2 ^ 2 / (m ^ 2 * (1 - p22)) - K2 / (m ^ 2 * (1 - p22)) := by ring
    linarith
  have hpref_nonneg : 0 ≤ d * n * m / (2 * (n + m)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hinner hpref_nonneg
  have hcancel : (d * n * m / (2 * (n + m))) * -(2 / n + 2 / m) = -d := by
    have hnm : n + m ≠ 0 := by linarith
    field_simp
    ring
  linarith

end BackboneCore

/-! ## 3. Theorem 1.4(a)–(d) Analytic Core -/

section FixedDAnalyticCore

/-- Poisson probability weight `e^{-Lambda} * Lambda^k / k!`. -/
noncomputable def poissonWeight (Λ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-Λ) * (Λ ^ k / (k.factorial : ℝ))

/-- Degree-2 Charlier polynomial `h(m) = (m - Lambda)^2 - m` (`paper.tex`, Section 6.1). -/
def charlier2 (Λ m : ℝ) : ℝ :=
  (m - Λ) ^ 2 - m

theorem summable_poissonWeight_mul_descFactorial (Λ : ℝ) (r : ℕ) :
    Summable (fun k : ℕ => poissonWeight Λ k * ((k.descFactorial r : ℕ) : ℝ)) := by
  induction r with
  | zero =>
    have h := (Real.summable_pow_div_factorial Λ).mul_left (Real.exp (-Λ))
    simpa [poissonWeight] using h
  | succ r ih =>
    rw [← summable_nat_add_iff 1]
    have hshift :
        (fun k : ℕ => poissonWeight Λ (k + 1) * (((k + 1).descFactorial (r + 1) : ℕ) : ℝ)) =
          fun k : ℕ => Λ * (poissonWeight Λ k * ((k.descFactorial r : ℕ) : ℝ)) := by
      ext k
      unfold poissonWeight
      rw [Nat.succ_descFactorial_succ, Nat.factorial_succ, pow_succ]
      push_cast
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hshift]
    exact ih.mul_left Λ

/-- Exact Poisson falling-factorial moment identity: `E[(M)_r] = Lambda^r` for all `Λ : ℝ`
and all `r : ℕ`. -/
theorem tsum_poissonWeight_mul_descFactorial (Λ : ℝ) (r : ℕ) :
    ∑' k : ℕ, poissonWeight Λ k * ((k.descFactorial r : ℕ) : ℝ) = Λ ^ r := by
  induction r with
  | zero =>
    simp only [Nat.descFactorial_zero, Nat.cast_one, mul_one, pow_zero]
    unfold poissonWeight
    have hexp : Real.exp Λ = ∑' k : ℕ, Λ ^ k / (k.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [tsum_mul_left, ← hexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  | succ r ih =>
    rw [Summable.tsum_eq_zero_add (summable_poissonWeight_mul_descFactorial Λ (r + 1))]
    have h0 : poissonWeight Λ 0 * (((0 : ℕ).descFactorial (r + 1) : ℕ) : ℝ) = 0 := by
      simp
    have hshift :
        (fun k : ℕ => poissonWeight Λ (k + 1) * (((k + 1).descFactorial (r + 1) : ℕ) : ℝ)) =
          fun k : ℕ => Λ * (poissonWeight Λ k * ((k.descFactorial r : ℕ) : ℝ)) := by
      ext k
      unfold poissonWeight
      rw [Nat.succ_descFactorial_succ, Nat.factorial_succ, pow_succ]
      push_cast
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [h0, zero_add, hshift, tsum_mul_left, ih, pow_succ']

private lemma cast_descFactorial_two (k : ℕ) :
    ((k.descFactorial 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    simp [Nat.descFactorial_succ]
    ring

private lemma cast_descFactorial_three (k : ℕ) :
    ((k.descFactorial 3 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
  rcases k with _ | _ | k
  · simp
  · simp [Nat.descFactorial_succ]
  · simp [Nat.descFactorial_succ]
    ring

private lemma cast_descFactorial_four (k : ℕ) :
    ((k.descFactorial 4 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
  rcases k with _ | _ | _ | k
  · simp
  · simp [Nat.descFactorial_succ]
  · simp [Nat.descFactorial_succ]
  · simp [Nat.descFactorial_succ]
    ring

/-- **Theorem 1.4(a) Charlier Mean**: `E_Pois[h(M)] = 0` for `h(M) = (M - Lambda)^2 - M`. -/
theorem poisson_charlier2_mean (Λ : ℝ) :
    ∑' k : ℕ, poissonWeight Λ k * charlier2 Λ (k : ℝ) = 0 := by
  have hdecomp :
      (fun k : ℕ => poissonWeight Λ k * charlier2 Λ (k : ℝ)) =
        fun k : ℕ =>
          (poissonWeight Λ k * ((k.descFactorial 2 : ℕ) : ℝ) +
            (-2 * Λ) * (poissonWeight Λ k * ((k.descFactorial 1 : ℕ) : ℝ))) +
          (Λ ^ 2) * (poissonWeight Λ k * ((k.descFactorial 0 : ℕ) : ℝ)) := by
    ext k
    simp only [charlier2, cast_descFactorial_two, Nat.descFactorial_one, Nat.descFactorial_zero,
      Nat.cast_one]
    ring
  rw [hdecomp]
  have hs0 := (summable_poissonWeight_mul_descFactorial Λ 0).mul_left (Λ ^ 2)
  have hs1 := (summable_poissonWeight_mul_descFactorial Λ 1).mul_left (-2 * Λ)
  have hs2 := summable_poissonWeight_mul_descFactorial Λ 2
  rw [Summable.tsum_add (hs2.add hs1) hs0, Summable.tsum_add hs2 hs1,
    tsum_mul_left, tsum_mul_left,
    tsum_poissonWeight_mul_descFactorial Λ 2,
    tsum_poissonWeight_mul_descFactorial Λ 1,
    tsum_poissonWeight_mul_descFactorial Λ 0]
  ring

/-- **Theorem 1.4(a) Charlier Orthogonality**: `E_Pois[M * h(M)] = 0` (yielding
`Cov(M, E - d M) = 0`). -/
theorem poisson_charlier2_cov_id (Λ : ℝ) :
    ∑' k : ℕ, poissonWeight Λ k * ((k : ℝ) * charlier2 Λ (k : ℝ)) = 0 := by
  have hdecomp :
      (fun k : ℕ => poissonWeight Λ k * ((k : ℝ) * charlier2 Λ (k : ℝ))) =
        fun k : ℕ =>
          (poissonWeight Λ k * ((k.descFactorial 3 : ℕ) : ℝ) +
            (2 - 2 * Λ) * (poissonWeight Λ k * ((k.descFactorial 2 : ℕ) : ℝ))) +
          (Λ ^ 2 - 2 * Λ) * (poissonWeight Λ k * ((k.descFactorial 1 : ℕ) : ℝ)) := by
    ext k
    simp only [charlier2, cast_descFactorial_three, cast_descFactorial_two, Nat.descFactorial_one]
    ring
  rw [hdecomp]
  have hs1 := (summable_poissonWeight_mul_descFactorial Λ 1).mul_left (Λ ^ 2 - 2 * Λ)
  have hs2 := (summable_poissonWeight_mul_descFactorial Λ 2).mul_left (2 - 2 * Λ)
  have hs3 := summable_poissonWeight_mul_descFactorial Λ 3
  rw [Summable.tsum_add (hs3.add hs2) hs1, Summable.tsum_add hs3 hs2,
    tsum_mul_left, tsum_mul_left,
    tsum_poissonWeight_mul_descFactorial Λ 3,
    tsum_poissonWeight_mul_descFactorial Λ 2,
    tsum_poissonWeight_mul_descFactorial Λ 1]
  ring

/-- **Theorem 1.4(a) Charlier Variance**: `E_Pois[h(M)^2] = 2 * Lambda^2`. -/
theorem poisson_charlier2_var (Λ : ℝ) :
    ∑' k : ℕ, poissonWeight Λ k * (charlier2 Λ (k : ℝ)) ^ 2 = 2 * Λ ^ 2 := by
  have hdecomp :
      (fun k : ℕ => poissonWeight Λ k * (charlier2 Λ (k : ℝ)) ^ 2) =
        fun k : ℕ =>
          (((poissonWeight Λ k * ((k.descFactorial 4 : ℕ) : ℝ) +
            (4 - 4 * Λ) * (poissonWeight Λ k * ((k.descFactorial 3 : ℕ) : ℝ))) +
            (2 - 8 * Λ + 6 * Λ ^ 2) * (poissonWeight Λ k * ((k.descFactorial 2 : ℕ) : ℝ))) +
            (4 * Λ ^ 2 - 4 * Λ ^ 3) * (poissonWeight Λ k * ((k.descFactorial 1 : ℕ) : ℝ))) +
            (Λ ^ 4) * (poissonWeight Λ k * ((k.descFactorial 0 : ℕ) : ℝ)) := by
    ext k
    simp only [charlier2, cast_descFactorial_four, cast_descFactorial_three,
      cast_descFactorial_two, Nat.descFactorial_one, Nat.descFactorial_zero, Nat.cast_one]
    ring
  rw [hdecomp]
  have hs0 := (summable_poissonWeight_mul_descFactorial Λ 0).mul_left (Λ ^ 4)
  have hs1 := (summable_poissonWeight_mul_descFactorial Λ 1).mul_left (4 * Λ ^ 2 - 4 * Λ ^ 3)
  have hs2 := (summable_poissonWeight_mul_descFactorial Λ 2).mul_left (2 - 8 * Λ + 6 * Λ ^ 2)
  have hs3 := (summable_poissonWeight_mul_descFactorial Λ 3).mul_left (4 - 4 * Λ)
  have hs4 := summable_poissonWeight_mul_descFactorial Λ 4
  rw [Summable.tsum_add (((hs4.add hs3).add hs2).add hs1) hs0,
    Summable.tsum_add ((hs4.add hs3).add hs2) hs1,
    Summable.tsum_add (hs4.add hs3) hs2,
    Summable.tsum_add hs4 hs3,
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_poissonWeight_mul_descFactorial Λ 4,
    tsum_poissonWeight_mul_descFactorial Λ 3,
    tsum_poissonWeight_mul_descFactorial Λ 2,
    tsum_poissonWeight_mul_descFactorial Λ 1,
    tsum_poissonWeight_mul_descFactorial Λ 0]
  ring

/-- **Theorem 1.4(a) Exact `Var(E - d M)` Identity** (`paper.tex`, Section 6.1):
`E[C(M, 2) p (1 - p)] + (p / 2)^2 * E[h(M)^2] = (Lambda d / 2) * (1 - d / Lambda) + d^2 / 2`
for `p = d / Lambda` (`Lambda != 0`). -/
theorem poisson_etilde_var_exact {Λ d : ℝ} (hΛ : Λ ≠ 0) :
    (∑' k : ℕ, poissonWeight Λ k * (((k.choose 2 : ℕ) : ℝ) * (d / Λ) * (1 - d / Λ))) +
      ((d / Λ) / 2) ^ 2 * (∑' k : ℕ, poissonWeight Λ k * (charlier2 Λ (k : ℝ)) ^ 2) =
      (Λ * d / 2) * (1 - d / Λ) + d ^ 2 / 2 := by
  have hbin :
      (fun k : ℕ => poissonWeight Λ k * (((k.choose 2 : ℕ) : ℝ) * (d / Λ) * (1 - d / Λ))) =
        fun k : ℕ => ((d / Λ) * (1 - d / Λ) / 2) *
          (poissonWeight Λ k * ((k.descFactorial 2 : ℕ) : ℝ)) := by
    ext k
    have hch : ((k.choose 2 : ℕ) : ℝ) = ((k.descFactorial 2 : ℕ) : ℝ) / 2 := by
      rw [Nat.choose_two_right, cast_descFactorial_two]
      have hdiv : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
      rw [Nat.cast_div hdiv (by norm_num)]
      cases k with
      | zero => simp
      | succ k => simp
    rw [hch]
    ring
  rw [hbin, tsum_mul_left, tsum_poissonWeight_mul_descFactorial Λ 2, poisson_charlier2_var]
  field_simp

/-- **Theorem 1.4(b), eq. (38)** (Cauchy-Schwarz backbone variance lower bound):
For every `d > 0`, `x^2 + (2 / d) * y^2 >= 2 * (x + y)^2 / (d + 2)`. -/
theorem backbone_var_lower_bound_cauchy_schwarz {d x y : ℝ} (hd : 0 < d) :
    2 * (x + y) ^ 2 / (d + 2) ≤ x ^ 2 + (2 / d) * y ^ 2 := by
  have hd2 : 0 < d + 2 := by linarith
  have hdiff :
      x ^ 2 + (2 / d) * y ^ 2 - 2 * (x + y) ^ 2 / (d + 2) =
        (d * x - 2 * y) ^ 2 / (d * (d + 2)) := by
    field_simp
    ring
  have hnn : 0 ≤ (d * x - 2 * y) ^ 2 / (d * (d + 2)) :=
    div_nonneg (sq_nonneg _) (mul_pos hd hd2).le
  linarith

/-- Consequence of `backbone_var_lower_bound_cauchy_schwarz` when `0 <= I <= x + y`:
`x^2 + (2 / d) * y^2 >= 2 * I^2 / (d + 2)`. -/
theorem backbone_var_lower_bound_of_sum_ge {d x y I : ℝ} (hd : 0 < d)
    (hI : 0 ≤ I) (hsum : I ≤ x + y) :
    2 * I ^ 2 / (d + 2) ≤ x ^ 2 + (2 / d) * y ^ 2 := by
  have hd2 : 0 < d + 2 := by linarith
  have hsq : I ^ 2 ≤ (x + y) ^ 2 := by nlinarith
  have hstep : 2 * I ^ 2 / (d + 2) ≤ 2 * (x + y) ^ 2 / (d + 2) := by
    exact div_le_div_of_nonneg_right (by linarith) hd2.le
  exact le_trans hstep (backbone_var_lower_bound_cauchy_schwarz hd)

/-- **Theorem 1.4(c)** quadratic inversion bound: if `d > 0`, `a_IS >= 0`, and
`m + (d / 2) * m^2 <= a_IS`, then `m <= (sqrt(1 + 2 d a_IS) - 1) / d = a_m(d)`. -/
theorem quad_am_upper_bound {d aIS m : ℝ} (hd : 0 < d) (ha : 0 ≤ aIS)
    (hquad : m + (d / 2) * m ^ 2 ≤ aIS) :
    m ≤ (Real.sqrt (1 + 2 * d * aIS) - 1) / d := by
  have hrad : 0 ≤ 1 + 2 * d * aIS := by nlinarith
  have hsq : (d * m + 1) ^ 2 ≤ (Real.sqrt (1 + 2 * d * aIS)) ^ 2 := by
    rw [Real.sq_sqrt hrad]
    nlinarith
  have hdm : d * m + 1 ≤ Real.sqrt (1 + 2 * d * aIS) := by
    nlinarith [Real.sqrt_nonneg (1 + 2 * d * aIS)]
  rw [le_div_iff₀ hd]
  linarith

/-- **Theorem 1.4(d) Lambert-W Strict Monotonicity**: `w ↦ w * exp w` is strictly increasing
on `[0, infinity)`. -/
theorem strictMonoOn_mul_exp :
    StrictMonoOn (fun w : ℝ => w * Real.exp w) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hexp_lt : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have hexp_a : 0 < Real.exp a := Real.exp_pos a
  have hexp_b : 0 < Real.exp b := Real.exp_pos b
  calc a * Real.exp a ≤ a * Real.exp b := mul_le_mul_of_nonneg_left hexp_lt.le ha0
    _ < b * Real.exp b := mul_lt_mul_of_pos_right hab hexp_b

/-- Uniqueness of the nonnegative Lambert-W solution to `w * exp w = s`. -/
theorem lambertW_unique {w₁ w₂ s : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (h₁ : w₁ * Real.exp w₁ = s) (h₂ : w₂ * Real.exp w₂ = s) :
    w₁ = w₂ :=
  strictMonoOn_mul_exp.injOn hw₁ hw₂ (h₁.trans h₂.symm)

/-- Uniqueness of the nonnegative Karp-Sipser branch solution `w = exp(-s w)` for `s > 0`. -/
theorem karp_sipser_branch_unique {s w₁ w₂ : ℝ} (hs : 0 < s) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (h₁ : w₁ = Real.exp (-s * w₁)) (h₂ : w₂ = Real.exp (-s * w₂)) :
    w₁ = w₂ := by
  have heq1 : (s * w₁) * Real.exp (s * w₁) = s := by
    calc (s * w₁) * Real.exp (s * w₁)
        = s * (Real.exp (-s * w₁) * Real.exp (s * w₁)) := by rw [← h₁]; ring
      _ = s * Real.exp (-s * w₁ + s * w₁) := by rw [← Real.exp_add]
      _ = s := by simp
  have heq2 : (s * w₂) * Real.exp (s * w₂) = s := by
    calc (s * w₂) * Real.exp (s * w₂)
        = s * (Real.exp (-s * w₂) * Real.exp (s * w₂)) := by rw [← h₂]; ring
      _ = s * Real.exp (-s * w₂ + s * w₂) := by rw [← Real.exp_add]
      _ = s := by simp
  have hsw : s * w₁ = s * w₂ :=
    lambertW_unique (mul_nonneg hs.le hw₁) (mul_nonneg hs.le hw₂) heq1 heq2
  exact mul_left_cancel₀ hs.ne' hsw

/-- **Theorem 1.4(d) Lambert-W ODE Identity** (`paper.tex`, Section 6.3):
Any differentiable branch `w(t)` solving `w(t) * exp(t * w(t)) = 1` near `s > 0` with `w(s) > 0`
satisfies `w'(s) = -w(s)^2 / (1 + s w(s))` and `(d/ds)(s w(s) + s^2 w(s)^2 / 2) = w(s)`. -/
theorem lambert_branch_ode {w : ℝ → ℝ} {s w' : ℝ}
    (hs : 0 < s) (hws : 0 < w s) (hd : HasDerivAt w w' s)
    (heq : ∀ᶠ t in nhds s, w t * Real.exp (t * w t) = 1) :
    w' = -(w s) ^ 2 / (1 + s * w s) ∧
      HasDerivAt (fun t => t * w t + t ^ 2 / 2 * (w t) ^ 2) (w s) s := by
  have htw : HasDerivAt (fun t => t * w t) (1 * w s + s * w') s :=
    (hasDerivAt_id s).fun_mul hd
  have hexp : HasDerivAt (fun t => Real.exp (t * w t))
      (Real.exp (s * w s) * (1 * w s + s * w')) s :=
    htw.exp
  have hprod : HasDerivAt (fun t => w t * Real.exp (t * w t))
      (w' * Real.exp (s * w s) + w s * (Real.exp (s * w s) * (1 * w s + s * w'))) s :=
    hd.fun_mul hexp
  have hzero : HasDerivAt (fun t => w t * Real.exp (t * w t)) 0 s :=
    (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq heq
  have hderiv0 : w' * Real.exp (s * w s) + w s * (Real.exp (s * w s) * (1 * w s + s * w')) = 0 :=
    hprod.unique hzero
  have hexp_pos : 0 < Real.exp (s * w s) := Real.exp_pos (s * w s)
  have hfac : Real.exp (s * w s) * (w' * (1 + s * w s) + (w s) ^ 2) = 0 := by linarith
  have hlin : w' * (1 + s * w s) + (w s) ^ 2 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hexp_pos.ne'
  have hden : 0 < 1 + s * w s := by nlinarith
  have hw'_eq : w' = -(w s) ^ 2 / (1 + s * w s) := by
    field_simp
    linarith
  refine ⟨hw'_eq, ?_⟩
  have hd_t2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((2 * s ^ (2 - 1)) / 2) s :=
    (hasDerivAt_pow 2 s).div_const 2
  have hd_w2 : HasDerivAt (fun t => (w t) ^ 2) (2 * (w s) ^ (2 - 1) * w') s :=
    (hasDerivAt_pow 2 (w s)).comp s hd
  have hF := htw.add (hd_t2.mul hd_w2)
  convert hF using 1
  rw [hw'_eq]
  field_simp
  ring

/-- **Theorem 1.4(d) Integral Identity** (`paper.tex`, Section 6.3):
`int_{d/2}^d (2 log s / s) ds = (2 log 2) log d - (log 2)^2` for every `d > 0`. -/
theorem integral_two_log_div_self_exact {d : ℝ} (hd : 0 < d) :
    ∫ s in (d / 2)..d, (2 * Real.log s) / s =
      (2 * Real.log 2) * Real.log d - (Real.log 2) ^ 2 := by
  have hle : d / 2 ≤ d := by linarith
  have hderiv : ∀ s ∈ Set.uIcc (d / 2) d,
      HasDerivAt (fun t : ℝ => (Real.log t) ^ 2) ((2 * Real.log s) / s) s := by
    intro s hs
    rw [Set.uIcc_of_le hle] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs.1
    have h1 := (Real.hasDerivAt_log hs_pos.ne').pow 2
    convert h1 using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ => (2 * Real.log s) / s) MeasureTheory.volume (d / 2) d := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs.1
    exact ((continuousAt_const.mul (Real.continuousAt_log hs_pos.ne')).div
      continuousAt_id hs_pos.ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    Real.log_div hd.ne' two_ne_zero]
  ring

/-- **Theorem 1.4(d), eq. (41) `8 log 2` Scaling Core**:
`(1 / (d/2)^2) * int_{d/2}^d (2 log s / s) ds = (8 log 2 log d - 4 (log 2)^2) / d^2`
for every `d > 0`. -/
theorem eight_log_two_scaling_identity {d : ℝ} (hd : 0 < d) :
    (1 / (d / 2) ^ 2) * (∫ s in (d / 2)..d, (2 * Real.log s) / s) =
      (8 * Real.log 2 * Real.log d - 4 * (Real.log 2) ^ 2) / d ^ 2 := by
  rw [integral_two_log_div_self_exact hd]
  field_simp
  ring

end FixedDAnalyticCore

end SparseIS.EdgeScaleAndBackboneCore
