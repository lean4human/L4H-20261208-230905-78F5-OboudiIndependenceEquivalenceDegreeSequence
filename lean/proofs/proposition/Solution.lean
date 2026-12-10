import Mathlib
import Target

/-! Counterexample. The trees on the vertices 0, ..., 7 with edges
{0,1} {0,4} {0,6} {0,7} {1,2} {2,3} {4,5} (degrees 4, 2, 2, 1, 2, 1, 1, 1) and
{0,1} {0,4} {0,7} {1,2} {1,3} {4,5} {4,6} (degrees 3, 3, 1, 1, 3, 1, 1, 1)
have the same independence polynomial 1 + 8x + 21x^2 + 23x^3 + 11x^4 + 2x^5 but different
degree sequences (only the first has a vertex of degree 4). Degrees and the numbers of
independent sets of each size are checked by `decide +kernel`. -/

open SimpleGraph

/-- Edges of the first tree. Vertex 0 has degree 4. -/
def oboudiE1 : List (ℕ × ℕ) := [(0, 1), (0, 4), (0, 6), (0, 7), (1, 2), (2, 3), (4, 5)]

/-- Edges of the second tree. Vertices 0, 1 and 4 have degree 3. -/
def oboudiE2 : List (ℕ × ℕ) := [(0, 1), (0, 4), (0, 7), (1, 2), (1, 3), (4, 5), (4, 6)]

def oboudiG1 : SimpleGraph (Fin 8) := SimpleGraph.fromRel fun i j => (i.val, j.val) ∈ oboudiE1

def oboudiG2 : SimpleGraph (Fin 8) := SimpleGraph.fromRel fun i j => (i.val, j.val) ∈ oboudiE2

instance : DecidableRel oboudiG1.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun i j : Fin 8 => (i.val, j.val) ∈ oboudiE1).Adj)

instance : DecidableRel oboudiG2.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun i j : Fin 8 => (i.val, j.val) ∈ oboudiE2).Adj)

theorem oboudi_deg1 : ∀ v : Fin 8, oboudiG1.degree v = ![4, 2, 2, 1, 2, 1, 1, 1] v := by
  decide +kernel

theorem oboudi_deg2 : ∀ v : Fin 8, oboudiG2.degree v = ![3, 3, 1, 1, 3, 1, 1, 1] v := by
  decide +kernel

theorem oboudi_deg1' (v : Fin 8) (i : Fintype (oboudiG1.neighborSet v)) :
    @SimpleGraph.degree _ oboudiG1 v i = ![4, 2, 2, 1, 2, 1, 1, 1] v := by
  convert oboudi_deg1 v

theorem oboudi_deg2' (v : Fin 8) (i : Fintype (oboudiG2.neighborSet v)) :
    @SimpleGraph.degree _ oboudiG2 v i = ![3, 3, 1, 1, 3, 1, 1, 1] v := by
  convert oboudi_deg2 v

theorem oboudi_G1_tree : oboudiG1.IsTree := by
  rw [isTree_iff_connected_and_card]
  constructor
  · have h : ∀ v, oboudiG1.Reachable 0 v := by
      intro v
      fin_cases v
      · exact Reachable.refl _
      · exact (show oboudiG1.Adj 0 1 by decide).reachable
      · exact (show oboudiG1.Adj 0 1 by decide).reachable.trans (show oboudiG1.Adj 1 2 by decide).reachable
      · exact ((show oboudiG1.Adj 0 1 by decide).reachable.trans
          (show oboudiG1.Adj 1 2 by decide).reachable).trans (show oboudiG1.Adj 2 3 by decide).reachable
      · exact (show oboudiG1.Adj 0 4 by decide).reachable
      · exact (show oboudiG1.Adj 0 4 by decide).reachable.trans (show oboudiG1.Adj 4 5 by decide).reachable
      · exact (show oboudiG1.Adj 0 6 by decide).reachable
      · exact (show oboudiG1.Adj 0 7 by decide).reachable
    exact Connected.mk (fun u v => (h u).symm.trans (h v))
  · have hs : ∑ v, oboudiG1.degree v = 2 * oboudiG1.edgeFinset.card := oboudiG1.sum_degrees_eq_twice_card_edges
    have h14 : ∑ v, oboudiG1.degree v = 14 := by decide +kernel
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

theorem oboudi_G2_tree : oboudiG2.IsTree := by
  rw [isTree_iff_connected_and_card]
  constructor
  · have h : ∀ v, oboudiG2.Reachable 0 v := by
      intro v
      fin_cases v
      · exact Reachable.refl _
      · exact (show oboudiG2.Adj 0 1 by decide).reachable
      · exact (show oboudiG2.Adj 0 1 by decide).reachable.trans (show oboudiG2.Adj 1 2 by decide).reachable
      · exact (show oboudiG2.Adj 0 1 by decide).reachable.trans (show oboudiG2.Adj 1 3 by decide).reachable
      · exact (show oboudiG2.Adj 0 4 by decide).reachable
      · exact (show oboudiG2.Adj 0 4 by decide).reachable.trans (show oboudiG2.Adj 4 5 by decide).reachable
      · exact (show oboudiG2.Adj 0 4 by decide).reachable.trans (show oboudiG2.Adj 4 6 by decide).reachable
      · exact (show oboudiG2.Adj 0 7 by decide).reachable
    exact Connected.mk (fun u v => (h u).symm.trans (h v))
  · have hs : ∑ v, oboudiG2.degree v = 2 * oboudiG2.edgeFinset.card := oboudiG2.sum_degrees_eq_twice_card_edges
    have h14 : ∑ v, oboudiG2.degree v = 14 := by decide +kernel
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

/-- Both trees have independence numbers 1, 8, 21, 23, 11, 2, 0, 0, 0. -/
theorem oboudi_indep_card_eq :
    ∀ r ∈ Finset.range 9, (oboudiG1.indepSetFinset r).card = (oboudiG2.indepSetFinset r).card := by
  decide +kernel

theorem oboudi_poly_eq : oboudiIndependencePolynomial oboudiG1 = oboudiIndependencePolynomial oboudiG2 := by
  unfold oboudiIndependencePolynomial
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have h := oboudi_indep_card_eq r hr
  have h' : Polynomial.C (((oboudiG1.indepSetFinset r).card : ℕ) : ℝ) * Polynomial.X ^ r =
      Polynomial.C (((oboudiG2.indepSetFinset r).card : ℕ) : ℝ) * Polynomial.X ^ r := by
    rw [h]
  convert h'

theorem oboudi_degseq_ne : oboudiDegreeSequence oboudiG1 ≠ oboudiDegreeSequence oboudiG2 := by
  intro h
  have c1 : (oboudiDegreeSequence oboudiG1).count 4 = 1 := by
    unfold oboudiDegreeSequence
    rw [(List.mergeSort_perm _ _).count_eq]
    simp only [oboudi_deg1']
    decide +kernel
  have c2 : (oboudiDegreeSequence oboudiG2).count 4 = 0 := by
    unfold oboudiDegreeSequence
    rw [(List.mergeSort_perm _ _).count_eq]
    simp only [oboudi_deg2']
    decide +kernel
  rw [h] at c1
  omega


theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  exact oboudi_degseq_ne (h 8 oboudiG1 oboudiG2 oboudi_G1_tree oboudi_G2_tree oboudi_poly_eq)
