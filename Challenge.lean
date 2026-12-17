module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Content

/-!
# Common late prime factors in short divisor windows

This comparison challenge states the finite localization result used in Section 4 of
*Large prime factors of products of irreducible polynomial values*. The main theorem
is `DivisorWindows.polynomial_delta`. It is uniform in the reference block of a fixed
count vector. It uses a finite weighted law on distinct prime draws. The estimate
comes from comparing the sections obtained by resampling one coordinate.

The contribution concerns admissible divisors. The asymptotic bound on the greatest
prime factor and Erdős problem 976 are outside the scope of this file.
-/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace DivisorWindows

section Definitions

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

/-- The mass of a finite event, with no normalization built into the notation. -/
def mass {α : Type*} [Fintype α] (w : α → ℝ) (E : α → Prop) : ℝ :=
  ∑ x : α with E x, w x

/-- Labels are independent and may have distinct alphabets and laws. -/
def joint (p : ∀ q, Ω q → ℝ) (ω : ∀ q, Ω q) : ℝ :=
  ∏ q, p q (ω q)

def values (x : ∀ q, Ω q → ℝ) (ω : ∀ q, Ω q) (q : ι) : ℝ := x q (ω q)

/-- Factors with block index at most t. -/
def first (b : ι → ℕ) (t : ℕ) : Finset ι := univ.filter fun q ↦ b q ≤ t

/-- Labels in the m blocks immediately after the reference index i. -/
def band (b : ι → ℕ) (i m : ℕ) : Finset ι := first b (i + m) \ first b i

/-- Only the forward intervals of length strictly larger than K are needed. -/
def dense (b : ι → ℕ) (i K J : ℕ) (D : Finset ι) : Prop :=
  ∀ m ∈ Ico (K + 1) (J - i + 1), 99 * m ≤ 100 * (band b i m ∩ D).card

/-- Upper count condition on the labels, independent of their realized values. -/
def counts (b : ι → ℕ) (i K J : ℕ) : Prop :=
  ∀ m ∈ Ico (K + 1) (J - i + 1), 100 * (band b i m).card ≤ 101 * m

def omissions (S : Finset ι) (m : ℕ) : Finset (Finset ι) :=
  S.powerset.filter fun U ↦ 50 * U.card ≤ m

/-- Unit logarithmic window in a prescribed family of labelled divisors. -/
def window (A : Finset (Finset ι)) (x : ι → ℝ) (v : ℝ) : Finset (Finset ι) :=
  A.filter fun D ↦ (∑ q ∈ D, x q) ∈ Set.Ioc v (v + 1)

def weight (w : ι → ℝ) (D : Finset ι) : ℝ := ∏ q ∈ D, w q

/-- Agreement of all late factors, without choosing a window or weights. -/
def shared (b : ι → ℕ) (i K J : ℕ) (x : ι → ℝ) : Prop :=
  ∀ D E, dense b i K J D → dense b i K J E →
    |(∑ q ∈ D, x q) - ∑ q ∈ E, x q| ≤ 1 →
    D \ first b (i + K) = E \ first b (i + K)

/-- A single realization works for every admissible subfamily, all weights and all translates. -/
def localized (b : ι → ℕ) (i K J : ℕ) (x : ι → ℝ) : Prop :=
  shared b i K J x ∧
  ∀ A : Finset (Finset ι), (∀ D ∈ A, dense b i K J D) →
    ∀ w : ι → ℝ, (∀ q, w q ∈ Set.Icc (0 : ℝ) 1) →
    ∀ v : ℝ, ∃ u : ℝ, (∑ D ∈ window A x v, weight w D) ≤
      ∑ D ∈ window (first b (i + K)).powerset x u, weight w D

/-- Geometric tail corresponding to the per-distance saving in the proof. -/
def tailBound (K : ℕ) : ℝ :=
  exp (-(79 / 100 : ℝ) * ((K : ℝ) + 1)) / (1 - exp (-(79 / 100 : ℝ)))

end Definitions

section Divisors

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

section Arithmetic

omit [Fintype ι]

/-- For distinct primes the labels parametrize actual divisors bijectively. -/
theorem divisor_labels (f : ι → ℕ) (hi : Function.Injective f)
    (hp : ∀ q, (f q).Prime) (S : Finset ι) :
    Squarefree (∏ q ∈ S, f q) ∧
      ∀ d : ℕ, d ∣ (∏ q ∈ S, f q) ↔ ∃! A : Finset ι, A ⊆ S ∧ ∏ q ∈ A, f q = d := by
  sorry

/-- The additive statistic in the windows is the logarithm of the integer product. -/
theorem log_product (f : ι → ℕ) (hp : ∀ q, (f q).Prime) (S : Finset ι) :
    log ((∏ q ∈ S, f q : ℕ) : ℝ) = ∑ q ∈ S, log (f q) := by
  sorry

end Arithmetic

def delta (A : Finset (Finset ι)) (x w : ι → ℝ) : ℝ :=
  ⨆ v : ℝ, ∑ D ∈ window A x v, weight w D

/-- The weighted multiplicity inequality follows for every subfamily obeying the forward
count condition, including the smaller admissible family in the paper. -/
theorem delta_le {y : ι → ℝ} (h : localized b i K J y)
    {A : Finset (Finset ι)} (hA : ∀ D ∈ A, dense b i K J D)
    {w : ι → ℝ} (hw : ∀ q, w q ∈ Set.Icc (0 : ℝ) 1) :
    delta A y w ≤ delta (first b (i + K)).powerset y w := by
  sorry

end Divisors

section Translation

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

theorem localized_of_shared {y : ι → ℝ} (h : shared b i K J y) : localized b i K J y := by
  sorry

end Translation

section Entropy

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

omit [Fintype ι] in
/-- Generating function estimate with no lower cutoff on m. -/
theorem omissions_bound (S : Finset ι) (hc : 100 * S.card ≤ 101 * m) :
    ((omissions S m).card : ℝ) ≤ exp ((105 / 1000 : ℝ) * m) := by
  sorry

end Entropy

section Localization

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

variable {v : (∀ q, Ω q) → ℝ}

/-- Uniform finite localization for independent labelled logarithms. -/
theorem localization (hb : ∀ q, b q ≤ J) (hc : counts b i K J)
    (hp : ∀ q a, 0 ≤ p q a) (hn : ∀ q, ∑ a, p q a = 1)
    (hx : ∀ q a, 0 ≤ x q a) (hB : ∀ ω, (∑ q ∈ first b i, values x ω q) ≤ B)
    (hC : 0 ≤ C)
    (hs : ∀ m ∈ Ico (K + 1) (J - i + 1), ∀ q, b q = i + m → ∀ t : ℝ,
      mass (p q) (fun a ↦ |x q a - t| ≤ B + 1) ≤ C * exp (-(m : ℝ))) :
    mass (joint p) (fun ω ↦ ¬ localized b i K J (values x ω)) ≤ C * tailBound K := by
  sorry

end Localization

section Concentration

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

section Prime

variable {α : Type*} [Fintype α] {P : α → ℕ} {u : α → ℝ} {j D B : ℝ}

/-- A prime logarithm concentration estimate from Chebyshev's theta bound alone. -/
theorem prime_concentration (hinj : Function.Injective P) (hprime : ∀ a, (P a).Prime)
    (hlo : ∀ a, exp (j - 1) ≤ log (P a)) (hu : ∀ a, 0 ≤ u a)
    (hD : 0 ≤ D) (hd : ∀ a, u a * P a ≤ D) (hB : 0 ≤ B) (t : ℝ) :
    mass u (fun a ↦ |log (P a) - t| ≤ B + 1) ≤
      (2 * B + 3) * (D * log 4 * exp (2 - j)) := by
  sorry

end Prime

end Concentration

section PrimeDraws

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

variable {P : ∀ q, Ω q → ℕ} {H : ℕ} {D R : ℝ}

/-- Only the first i blocks enter this cap. -/
def cap (b : ι → ℕ) (i H : ℕ) : Prop :=
  ∀ j ≤ i, (univ.filter fun q ↦ b q = j).card ≤ H

/-- Label alphabets consist of primes in the prescribed logarithmic blocks. -/
def primeBlocks (b : ι → ℕ) (P : ∀ q, Ω q → ℕ) : Prop :=
  (∀ q, Function.Injective (P q)) ∧ (∀ q a, (P q a).Prime) ∧
  ∀ q a, log (P q a) ∈ Set.Ioc (exp (b q - 1 : ℝ)) (exp (b q))

def logs (P : ∀ q, Ω q → ℕ) (q : ι) (a : Ω q) : ℝ := log (P q a)

def primeConstant (H : ℕ) (D : ℝ) : ℝ :=
  (4 * H + 3) * (D * log 4 * exp 2)

def distinct (P : ∀ q, Ω q → ℕ) (ω : ∀ q, Ω q) : Prop :=
  Function.Injective fun q ↦ P q (ω q)

/-- No estimate of the concentration of prime draws is assumed. -/
theorem prime_localization (hb : ∀ q, b q ≤ J) (hc : counts b i K J) (hH : cap b i H)
    (hP : primeBlocks b P) (hp : ∀ q a, 0 ≤ p q a) (hn : ∀ q, ∑ a, p q a = 1)
    (hD : 0 ≤ D) (hd : ∀ q, i + K < b q → ∀ a, p q a * P q a ≤ D) :
    mass (joint p) (fun ω ↦ ¬ localized b i K J (values (logs P) ω)) ≤
      primeConstant H D * tailBound K := by
  sorry

end PrimeDraws

section DistinctDraws

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

variable {P : ∀ q, Ω q → ℕ} {H : ℕ} {D R : ℝ}

/-- Weighted sampling without replacement, with a linear loss for excluding previously
used primes. No lower cutoff on K or normalization of the atom weights is required. -/
theorem distinct_localization (hb : ∀ q, b q ≤ J) (hc : counts b i K J) (hH : cap b i H)
    (hP : primeBlocks b P) (hp : ∀ q a, 0 ≤ p q a)
    (hD : 0 ≤ D) (hd : ∀ q, i + K < b q → ∀ a, p q a * P q a ≤ D)
    (hr : ∀ q, i + K < b q → R ≤ ∑ a, p q a) :
    R * mass (joint p) (fun ω ↦ distinct P ω ∧ ¬ localized b i K J (values (logs P) ω)) ≤
      (primeConstant H D + 10 * D) * tailBound K * mass (joint p) (distinct P) := by
  sorry

end DistinctDraws

section RootOdds

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

variable {P : ∀ q, Ω q → ℕ} {H : ℕ} {R : ℝ}

open Polynomial

/-- Distinct roots modulo a prime. The value at a nonprime is unused. -/
def rho (f : ℤ[X]) (p : ℕ) : ℕ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (univ.filter fun a : ZMod p ↦ (f.map (Int.castRingHom (ZMod p))).eval a = 0).card
  else 0

/-- The odds of divisibility, before normalization and conditioning on a block count. -/
def odds (f : ℤ[X]) (p : ℕ) : ℝ := (rho f p : ℝ) / ((p : ℝ) - rho f p)

def rootWeight (f : ℤ[X]) (P : ∀ q, Ω q → ℕ) (q : ι) (a : Ω q) : ℝ :=
  odds f (P q a)

variable {f : ℤ[X]}

theorem rho_le_degree (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {l : ℕ} (hl : l.Prime) : rho f l ≤ f.natDegree := by
  sorry

/-- Uniform fixed-count estimate for the root-odds law of an irreducible integer polynomial.
Each label may have its own finite prime alphabet. Distinctness is enforced in both sums. -/
theorem polynomial_localization (hf : Irreducible f) (hdeg : 2 ≤ f.natDegree)
    (hb : ∀ q, b q ≤ J) (hc : counts b i K J) (hH : cap b i H)
    (hP : primeBlocks b P) (hlarge : ∀ q a, 2 * f.natDegree ≤ P q a)
    (hr : ∀ q, i + K < b q → R ≤ ∑ a, odds f (P q a)) :
    R * mass (joint (rootWeight f P))
        (fun ω ↦ distinct P ω ∧ ¬ localized b i K J (values (logs P) ω)) ≤
      (primeConstant H (2 * f.natDegree) + 20 * f.natDegree) * tailBound K *
        mass (joint (rootWeight f P)) (distinct P) := by
  sorry

end RootOdds

section Admissibility

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

variable {P : ∀ q, Ω q → ℕ} {H : ℕ} {R : ℝ}

open Polynomial

/-- Full admissibility uses every sufficiently long interval, as in (12). -/
def admissible (b : ι → ℕ) (K J H : ℕ) (A : Finset ι) : Prop :=
  (∀ j ≤ J, (A.filter fun q ↦ b q = j).card ≤ H) ∧
  ∀ t m : ℕ, K ≤ m → t + m ≤ J → 99 * m ≤ 100 * (band b t m ∩ A).card

def admitted (b : ι → ℕ) (K J H : ℕ) : Finset (Finset ι) :=
  (univ : Finset ι).powerset.filter (admissible b K J H)

/-- A simultaneous failure, allowing the weights to depend on the whole draw. -/
def exceeds (b : ι → ℕ) (i K J H : ℕ) (y : ι → ℝ) : Prop :=
  ∃ w : ι → ℝ, (∀ q, w q ∈ Set.Icc (0 : ℝ) 1) ∧
    delta (first b (i + K)).powerset y w < delta (admitted b K J H) y w

/-- A finite version of the exceptional set estimate for (15) under the root-odds law.
The reference index is arbitrary, so in particular it may maximize a statistic of the
fixed block counts. -/
theorem polynomial_delta {f : ℤ[X]} (hf : Irreducible f) (hdeg : 2 ≤ f.natDegree)
    (hb : ∀ q, b q ≤ J) (hc : counts b i K J) (hH : cap b i H)
    (hP : primeBlocks b P) (hlarge : ∀ q a, 2 * f.natDegree ≤ P q a)
    (hR : 0 ≤ R) (hr : ∀ q, i + K < b q → R ≤ ∑ a, odds f (P q a)) :
    R * mass (joint (rootWeight f P))
        (fun ω ↦ distinct P ω ∧ exceeds b i K J H (values (logs P) ω)) ≤
      (primeConstant H (2 * f.natDegree) + 20 * f.natDegree) * tailBound K *
        mass (joint (rootWeight f P)) (distinct P) := by
  sorry

end Admissibility

end DivisorWindows
