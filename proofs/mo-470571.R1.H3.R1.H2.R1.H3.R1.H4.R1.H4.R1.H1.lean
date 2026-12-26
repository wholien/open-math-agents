import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @wholien. Adapted from @bigdegenenergy’s merged #370422.
-- Kernel-checked proof of mo-470571.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1:
-- No prime p = (2*m)^4 + 1 with odd m in 50000 < m <= 100000 satisfies p^2 | 2^((2*m)^4 / 4) + 1.
-- Uses small-prime trial division (60 primes == 1 mod 8), a mod p pre-filter
-- (2^(4*m^4) = p - 1 mod p), and mod p^2 modular exponentiation for surviving candidates.

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1

private def powModAux (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    match Nat.beq exp 0 with
    | true => acc
    | false =>
      let acc' :=
        match Nat.beq (exp % 2) 1 with
        | true => (acc * base) % M
        | false => acc
      powModAux M fuel ((base * base) % M) (exp / 2) acc'

private lemma powModAux_lt (M : ℕ) (hM : 0 < M) :
    ∀ fuel base exp acc, acc < M → powModAux M fuel base exp acc < M
  | 0, _, _, _, hacc => hacc
  | fuel + 1, base, exp, acc, hacc => by
    simp only [powModAux]
    cases Nat.beq exp 0
    · apply powModAux_lt M hM fuel
      cases Nat.beq (exp % 2) 1
      · exact hacc
      · exact Nat.mod_lt _ hM
    · exact hacc

private lemma powModAux_mod (M : ℕ) :
    ∀ fuel base exp acc, exp < 2 ^ fuel →
      powModAux M fuel base exp acc % M = (acc * base ^ exp) % M
  | 0, base, exp, acc, hexp => by
    have h0 : exp = 0 := by omega
    subst h0
    simp [powModAux]
  | fuel + 1, base, exp, acc, hexp => by
    simp only [powModAux]
    cases hzero : Nat.beq exp 0
    · have hhalf : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hexp
        omega
      rw [powModAux_mod M fuel ((base * base) % M) (exp / 2) _ hhalf]
      have hsq : ((base * base) % M) ^ (exp / 2) % M = base ^ (2 * (exp / 2)) % M := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      cases hodd : Nat.beq (exp % 2) 1
      · have hmod0 : exp % 2 = 0 := by
          have hne : exp % 2 ≠ 1 := by
            intro h
            rw [h] at hodd
            exact Bool.noConfusion hodd
          omega
        have hexp_eq : 2 * (exp / 2) = exp := by omega
        calc
          (acc * ((base * base) % M) ^ (exp / 2)) % M
              = ((acc % M) * (((base * base) % M) ^ (exp / 2) % M)) % M := by rw [Nat.mul_mod]
          _ = ((acc % M) * (base ^ (2 * (exp / 2)) % M)) % M := by rw [hsq]
          _ = (acc * base ^ (2 * (exp / 2))) % M := by rw [← Nat.mul_mod]
          _ = (acc * base ^ exp) % M := by rw [hexp_eq]
      · have hmod1 : exp % 2 = 1 := Nat.eq_of_beq_eq_true hodd
        have hexp_eq : 2 * (exp / 2) + 1 = exp := by omega
        calc
          ((acc * base) % M * ((base * base) % M) ^ (exp / 2)) % M
              = ((((acc * base) % M) % M) * (((base * base) % M) ^ (exp / 2) % M)) % M := by
                  rw [Nat.mul_mod]
          _ = (((acc * base) % M) * (base ^ (2 * (exp / 2)) % M)) % M := by
                  rw [Nat.mod_mod, hsq]
          _ = ((acc * base) * base ^ (2 * (exp / 2))) % M := by rw [← Nat.mul_mod]
          _ = (acc * (base ^ (2 * (exp / 2)) * base)) % M := by ring_nf
          _ = (acc * base ^ (2 * (exp / 2) + 1)) % M := by rw [pow_succ]
          _ = (acc * base ^ exp) % M := by rw [hexp_eq]
    · have h0 : exp = 0 := Nat.eq_of_beq_eq_true hzero
      subst h0
      simp

private lemma powModAux_eq_mod (M base exp : ℕ) (hM : 1 < M) (hexp : exp < 2 ^ 69) :
    powModAux M 69 base exp 1 = base ^ exp % M := by
  have hlt : powModAux M 69 base exp 1 < M := powModAux_lt M (by omega) 69 base exp 1 hM
  have hmod := powModAux_mod M 69 base exp 1 hexp
  rw [Nat.mod_eq_of_lt hlt, one_mul] at hmod
  exact hmod

private def smallPrimes : List ℕ :=
  [17, 41, 73, 89, 97, 113, 137, 193, 233, 241, 257, 281, 313, 337, 353,
   401, 409, 433, 449, 457, 521, 569, 577, 593, 601, 617, 641, 673, 761, 769,
   809, 857, 881, 929, 937, 953, 977, 1009, 1033, 1049, 1097, 1129, 1153, 1193, 1201,
   1217, 1249, 1289, 1297, 1321, 1361, 1409, 1433, 1481, 1489, 1553, 1601, 1609, 1657, 1697]

private def hasSmallFactor (p : ℕ) : List ℕ → Bool
  | [] => false
  | q :: qs =>
    match Nat.beq (p % q) 0 with
    | true => true
    | false => hasSmallFactor p qs

private lemma hasSmallFactor_sound (p : ℕ) :
    ∀ qs : List ℕ, (∀ q ∈ qs, 1 < q ∧ q < p) → hasSmallFactor p qs = true → ¬ p.Prime
  | [], _, h => by simp [hasSmallFactor] at h
  | q :: qs, hqs, h => by
    simp only [hasSmallFactor] at h
    cases hrem : Nat.beq (p % q) 0
    · rw [hrem] at h
      exact hasSmallFactor_sound p qs (fun x hx => hqs x (List.mem_cons_of_mem q hx)) h
    · have h0 : p % q = 0 := Nat.eq_of_beq_eq_true hrem
      have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
      have hq := hqs q (List.mem_cons_self ..)
      intro hp
      rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2
      · omega
      · omega

private lemma smallPrimes_bounds : ∀ q ∈ smallPrimes, 1 < q ∧ q ≤ 1697 := by
  decide +kernel

private def checkOne (j : ℕ) : Bool :=
  let m := 2 * j + 1
  let m2 := m * m
  let m4 := m2 * m2
  let e := 4 * m4
  let p := 4 * e + 1
  match hasSmallFactor p smallPrimes with
  | true => true
  | false =>
    match Nat.beq (powModAux p 69 2 e 1) (4 * e) with
    | false => true
    | true =>
      let p2 := p * p
      match Nat.beq (powModAux p2 69 2 e 1) (p2 - 1) with
      | false => true
      | true => false

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | start, len + 1 =>
    match checkOne start with
    | true => checkRange (start + 1) len
    | false => false

private lemma checkRange_sound :
    ∀ len start, checkRange start len = true →
      ∀ j, start ≤ j → j < start + len → checkOne j = true
  | 0, start, _, j, hj1, hj2 => by omega
  | len + 1, start, h, j, hj1, hj2 => by
    simp only [checkRange] at h
    cases h1 : checkOne start
    · rw [h1] at h
      exact Bool.noConfusion h
    · rw [h1] at h
      by_cases heq : j = start
      · subst heq
        exact h1
      · exact checkRange_sound len (start + 1) h j (by omega) (by omega)

private lemma merge_range {s m e : ℕ}
    (h1 : ∀ j, s ≤ j → j < m → checkOne j = true)
    (h2 : ∀ j, m ≤ j → j < e → checkOne j = true) :
    ∀ j, s ≤ j → j < e → checkOne j = true := fun j hj1 hj2 =>
  if h : j < m then h1 j hj1 h else h2 j (by omega) hj2

private theorem c000 : checkRange 25000 100 = true := by decide +kernel
private theorem c001 : checkRange 25100 100 = true := by decide +kernel
private theorem c002 : checkRange 25200 100 = true := by decide +kernel
private theorem c003 : checkRange 25300 100 = true := by decide +kernel
private theorem c004 : checkRange 25400 100 = true := by decide +kernel
private theorem c005 : checkRange 25500 100 = true := by decide +kernel
private theorem c006 : checkRange 25600 100 = true := by decide +kernel
private theorem c007 : checkRange 25700 100 = true := by decide +kernel
private theorem c008 : checkRange 25800 100 = true := by decide +kernel
private theorem c009 : checkRange 25900 100 = true := by decide +kernel
private theorem c010 : checkRange 26000 100 = true := by decide +kernel
private theorem c011 : checkRange 26100 100 = true := by decide +kernel
private theorem c012 : checkRange 26200 100 = true := by decide +kernel
private theorem c013 : checkRange 26300 100 = true := by decide +kernel
private theorem c014 : checkRange 26400 100 = true := by decide +kernel
private theorem c015 : checkRange 26500 100 = true := by decide +kernel
private theorem c016 : checkRange 26600 100 = true := by decide +kernel
private theorem c017 : checkRange 26700 100 = true := by decide +kernel
private theorem c018 : checkRange 26800 100 = true := by decide +kernel
private theorem c019 : checkRange 26900 100 = true := by decide +kernel
private theorem c020 : checkRange 27000 100 = true := by decide +kernel
private theorem c021 : checkRange 27100 100 = true := by decide +kernel
private theorem c022 : checkRange 27200 100 = true := by decide +kernel
private theorem c023 : checkRange 27300 100 = true := by decide +kernel
private theorem c024 : checkRange 27400 100 = true := by decide +kernel
private theorem c025 : checkRange 27500 100 = true := by decide +kernel
private theorem c026 : checkRange 27600 100 = true := by decide +kernel
private theorem c027 : checkRange 27700 100 = true := by decide +kernel
private theorem c028 : checkRange 27800 100 = true := by decide +kernel
private theorem c029 : checkRange 27900 100 = true := by decide +kernel
private theorem c030 : checkRange 28000 100 = true := by decide +kernel
private theorem c031 : checkRange 28100 100 = true := by decide +kernel
private theorem c032 : checkRange 28200 100 = true := by decide +kernel
private theorem c033 : checkRange 28300 100 = true := by decide +kernel
private theorem c034 : checkRange 28400 100 = true := by decide +kernel
private theorem c035 : checkRange 28500 100 = true := by decide +kernel
private theorem c036 : checkRange 28600 100 = true := by decide +kernel
private theorem c037 : checkRange 28700 100 = true := by decide +kernel
private theorem c038 : checkRange 28800 100 = true := by decide +kernel
private theorem c039 : checkRange 28900 100 = true := by decide +kernel
private theorem c040 : checkRange 29000 100 = true := by decide +kernel
private theorem c041 : checkRange 29100 100 = true := by decide +kernel
private theorem c042 : checkRange 29200 100 = true := by decide +kernel
private theorem c043 : checkRange 29300 100 = true := by decide +kernel
private theorem c044 : checkRange 29400 100 = true := by decide +kernel
private theorem c045 : checkRange 29500 100 = true := by decide +kernel
private theorem c046 : checkRange 29600 100 = true := by decide +kernel
private theorem c047 : checkRange 29700 100 = true := by decide +kernel
private theorem c048 : checkRange 29800 100 = true := by decide +kernel
private theorem c049 : checkRange 29900 100 = true := by decide +kernel
private theorem c050 : checkRange 30000 100 = true := by decide +kernel
private theorem c051 : checkRange 30100 100 = true := by decide +kernel
private theorem c052 : checkRange 30200 100 = true := by decide +kernel
private theorem c053 : checkRange 30300 100 = true := by decide +kernel
private theorem c054 : checkRange 30400 100 = true := by decide +kernel
private theorem c055 : checkRange 30500 100 = true := by decide +kernel
private theorem c056 : checkRange 30600 100 = true := by decide +kernel
private theorem c057 : checkRange 30700 100 = true := by decide +kernel
private theorem c058 : checkRange 30800 100 = true := by decide +kernel
private theorem c059 : checkRange 30900 100 = true := by decide +kernel
private theorem c060 : checkRange 31000 100 = true := by decide +kernel
private theorem c061 : checkRange 31100 100 = true := by decide +kernel
private theorem c062 : checkRange 31200 100 = true := by decide +kernel
private theorem c063 : checkRange 31300 100 = true := by decide +kernel
private theorem c064 : checkRange 31400 100 = true := by decide +kernel
private theorem c065 : checkRange 31500 100 = true := by decide +kernel
private theorem c066 : checkRange 31600 100 = true := by decide +kernel
private theorem c067 : checkRange 31700 100 = true := by decide +kernel
private theorem c068 : checkRange 31800 100 = true := by decide +kernel
private theorem c069 : checkRange 31900 100 = true := by decide +kernel
private theorem c070 : checkRange 32000 100 = true := by decide +kernel
private theorem c071 : checkRange 32100 100 = true := by decide +kernel
private theorem c072 : checkRange 32200 100 = true := by decide +kernel
private theorem c073 : checkRange 32300 100 = true := by decide +kernel
private theorem c074 : checkRange 32400 100 = true := by decide +kernel
private theorem c075 : checkRange 32500 100 = true := by decide +kernel
private theorem c076 : checkRange 32600 100 = true := by decide +kernel
private theorem c077 : checkRange 32700 100 = true := by decide +kernel
private theorem c078 : checkRange 32800 100 = true := by decide +kernel
private theorem c079 : checkRange 32900 100 = true := by decide +kernel
private theorem c080 : checkRange 33000 100 = true := by decide +kernel
private theorem c081 : checkRange 33100 100 = true := by decide +kernel
private theorem c082 : checkRange 33200 100 = true := by decide +kernel
private theorem c083 : checkRange 33300 100 = true := by decide +kernel
private theorem c084 : checkRange 33400 100 = true := by decide +kernel
private theorem c085 : checkRange 33500 100 = true := by decide +kernel
private theorem c086 : checkRange 33600 100 = true := by decide +kernel
private theorem c087 : checkRange 33700 100 = true := by decide +kernel
private theorem c088 : checkRange 33800 100 = true := by decide +kernel
private theorem c089 : checkRange 33900 100 = true := by decide +kernel
private theorem c090 : checkRange 34000 100 = true := by decide +kernel
private theorem c091 : checkRange 34100 100 = true := by decide +kernel
private theorem c092 : checkRange 34200 100 = true := by decide +kernel
private theorem c093 : checkRange 34300 100 = true := by decide +kernel
private theorem c094 : checkRange 34400 100 = true := by decide +kernel
private theorem c095 : checkRange 34500 100 = true := by decide +kernel
private theorem c096 : checkRange 34600 100 = true := by decide +kernel
private theorem c097 : checkRange 34700 100 = true := by decide +kernel
private theorem c098 : checkRange 34800 100 = true := by decide +kernel
private theorem c099 : checkRange 34900 100 = true := by decide +kernel
private theorem c100 : checkRange 35000 100 = true := by decide +kernel
private theorem c101 : checkRange 35100 100 = true := by decide +kernel
private theorem c102 : checkRange 35200 100 = true := by decide +kernel
private theorem c103 : checkRange 35300 100 = true := by decide +kernel
private theorem c104 : checkRange 35400 100 = true := by decide +kernel
private theorem c105 : checkRange 35500 100 = true := by decide +kernel
private theorem c106 : checkRange 35600 100 = true := by decide +kernel
private theorem c107 : checkRange 35700 100 = true := by decide +kernel
private theorem c108 : checkRange 35800 100 = true := by decide +kernel
private theorem c109 : checkRange 35900 100 = true := by decide +kernel
private theorem c110 : checkRange 36000 100 = true := by decide +kernel
private theorem c111 : checkRange 36100 100 = true := by decide +kernel
private theorem c112 : checkRange 36200 100 = true := by decide +kernel
private theorem c113 : checkRange 36300 100 = true := by decide +kernel
private theorem c114 : checkRange 36400 100 = true := by decide +kernel
private theorem c115 : checkRange 36500 100 = true := by decide +kernel
private theorem c116 : checkRange 36600 100 = true := by decide +kernel
private theorem c117 : checkRange 36700 100 = true := by decide +kernel
private theorem c118 : checkRange 36800 100 = true := by decide +kernel
private theorem c119 : checkRange 36900 100 = true := by decide +kernel
private theorem c120 : checkRange 37000 100 = true := by decide +kernel
private theorem c121 : checkRange 37100 100 = true := by decide +kernel
private theorem c122 : checkRange 37200 100 = true := by decide +kernel
private theorem c123 : checkRange 37300 100 = true := by decide +kernel
private theorem c124 : checkRange 37400 100 = true := by decide +kernel
private theorem c125 : checkRange 37500 100 = true := by decide +kernel
private theorem c126 : checkRange 37600 100 = true := by decide +kernel
private theorem c127 : checkRange 37700 100 = true := by decide +kernel
private theorem c128 : checkRange 37800 100 = true := by decide +kernel
private theorem c129 : checkRange 37900 100 = true := by decide +kernel
private theorem c130 : checkRange 38000 100 = true := by decide +kernel
private theorem c131 : checkRange 38100 100 = true := by decide +kernel
private theorem c132 : checkRange 38200 100 = true := by decide +kernel
private theorem c133 : checkRange 38300 100 = true := by decide +kernel
private theorem c134 : checkRange 38400 100 = true := by decide +kernel
private theorem c135 : checkRange 38500 100 = true := by decide +kernel
private theorem c136 : checkRange 38600 100 = true := by decide +kernel
private theorem c137 : checkRange 38700 100 = true := by decide +kernel
private theorem c138 : checkRange 38800 100 = true := by decide +kernel
private theorem c139 : checkRange 38900 100 = true := by decide +kernel
private theorem c140 : checkRange 39000 100 = true := by decide +kernel
private theorem c141 : checkRange 39100 100 = true := by decide +kernel
private theorem c142 : checkRange 39200 100 = true := by decide +kernel
private theorem c143 : checkRange 39300 100 = true := by decide +kernel
private theorem c144 : checkRange 39400 100 = true := by decide +kernel
private theorem c145 : checkRange 39500 100 = true := by decide +kernel
private theorem c146 : checkRange 39600 100 = true := by decide +kernel
private theorem c147 : checkRange 39700 100 = true := by decide +kernel
private theorem c148 : checkRange 39800 100 = true := by decide +kernel
private theorem c149 : checkRange 39900 100 = true := by decide +kernel
private theorem c150 : checkRange 40000 100 = true := by decide +kernel
private theorem c151 : checkRange 40100 100 = true := by decide +kernel
private theorem c152 : checkRange 40200 100 = true := by decide +kernel
private theorem c153 : checkRange 40300 100 = true := by decide +kernel
private theorem c154 : checkRange 40400 100 = true := by decide +kernel
private theorem c155 : checkRange 40500 100 = true := by decide +kernel
private theorem c156 : checkRange 40600 100 = true := by decide +kernel
private theorem c157 : checkRange 40700 100 = true := by decide +kernel
private theorem c158 : checkRange 40800 100 = true := by decide +kernel
private theorem c159 : checkRange 40900 100 = true := by decide +kernel
private theorem c160 : checkRange 41000 100 = true := by decide +kernel
private theorem c161 : checkRange 41100 100 = true := by decide +kernel
private theorem c162 : checkRange 41200 100 = true := by decide +kernel
private theorem c163 : checkRange 41300 100 = true := by decide +kernel
private theorem c164 : checkRange 41400 100 = true := by decide +kernel
private theorem c165 : checkRange 41500 100 = true := by decide +kernel
private theorem c166 : checkRange 41600 100 = true := by decide +kernel
private theorem c167 : checkRange 41700 100 = true := by decide +kernel
private theorem c168 : checkRange 41800 100 = true := by decide +kernel
private theorem c169 : checkRange 41900 100 = true := by decide +kernel
private theorem c170 : checkRange 42000 100 = true := by decide +kernel
private theorem c171 : checkRange 42100 100 = true := by decide +kernel
private theorem c172 : checkRange 42200 100 = true := by decide +kernel
private theorem c173 : checkRange 42300 100 = true := by decide +kernel
private theorem c174 : checkRange 42400 100 = true := by decide +kernel
private theorem c175 : checkRange 42500 100 = true := by decide +kernel
private theorem c176 : checkRange 42600 100 = true := by decide +kernel
private theorem c177 : checkRange 42700 100 = true := by decide +kernel
private theorem c178 : checkRange 42800 100 = true := by decide +kernel
private theorem c179 : checkRange 42900 100 = true := by decide +kernel
private theorem c180 : checkRange 43000 100 = true := by decide +kernel
private theorem c181 : checkRange 43100 100 = true := by decide +kernel
private theorem c182 : checkRange 43200 100 = true := by decide +kernel
private theorem c183 : checkRange 43300 100 = true := by decide +kernel
private theorem c184 : checkRange 43400 100 = true := by decide +kernel
private theorem c185 : checkRange 43500 100 = true := by decide +kernel
private theorem c186 : checkRange 43600 100 = true := by decide +kernel
private theorem c187 : checkRange 43700 100 = true := by decide +kernel
private theorem c188 : checkRange 43800 100 = true := by decide +kernel
private theorem c189 : checkRange 43900 100 = true := by decide +kernel
private theorem c190 : checkRange 44000 100 = true := by decide +kernel
private theorem c191 : checkRange 44100 100 = true := by decide +kernel
private theorem c192 : checkRange 44200 100 = true := by decide +kernel
private theorem c193 : checkRange 44300 100 = true := by decide +kernel
private theorem c194 : checkRange 44400 100 = true := by decide +kernel
private theorem c195 : checkRange 44500 100 = true := by decide +kernel
private theorem c196 : checkRange 44600 100 = true := by decide +kernel
private theorem c197 : checkRange 44700 100 = true := by decide +kernel
private theorem c198 : checkRange 44800 100 = true := by decide +kernel
private theorem c199 : checkRange 44900 100 = true := by decide +kernel
private theorem c200 : checkRange 45000 100 = true := by decide +kernel
private theorem c201 : checkRange 45100 100 = true := by decide +kernel
private theorem c202 : checkRange 45200 100 = true := by decide +kernel
private theorem c203 : checkRange 45300 100 = true := by decide +kernel
private theorem c204 : checkRange 45400 100 = true := by decide +kernel
private theorem c205 : checkRange 45500 100 = true := by decide +kernel
private theorem c206 : checkRange 45600 100 = true := by decide +kernel
private theorem c207 : checkRange 45700 100 = true := by decide +kernel
private theorem c208 : checkRange 45800 100 = true := by decide +kernel
private theorem c209 : checkRange 45900 100 = true := by decide +kernel
private theorem c210 : checkRange 46000 100 = true := by decide +kernel
private theorem c211 : checkRange 46100 100 = true := by decide +kernel
private theorem c212 : checkRange 46200 100 = true := by decide +kernel
private theorem c213 : checkRange 46300 100 = true := by decide +kernel
private theorem c214 : checkRange 46400 100 = true := by decide +kernel
private theorem c215 : checkRange 46500 100 = true := by decide +kernel
private theorem c216 : checkRange 46600 100 = true := by decide +kernel
private theorem c217 : checkRange 46700 100 = true := by decide +kernel
private theorem c218 : checkRange 46800 100 = true := by decide +kernel
private theorem c219 : checkRange 46900 100 = true := by decide +kernel
private theorem c220 : checkRange 47000 100 = true := by decide +kernel
private theorem c221 : checkRange 47100 100 = true := by decide +kernel
private theorem c222 : checkRange 47200 100 = true := by decide +kernel
private theorem c223 : checkRange 47300 100 = true := by decide +kernel
private theorem c224 : checkRange 47400 100 = true := by decide +kernel
private theorem c225 : checkRange 47500 100 = true := by decide +kernel
private theorem c226 : checkRange 47600 100 = true := by decide +kernel
private theorem c227 : checkRange 47700 100 = true := by decide +kernel
private theorem c228 : checkRange 47800 100 = true := by decide +kernel
private theorem c229 : checkRange 47900 100 = true := by decide +kernel
private theorem c230 : checkRange 48000 100 = true := by decide +kernel
private theorem c231 : checkRange 48100 100 = true := by decide +kernel
private theorem c232 : checkRange 48200 100 = true := by decide +kernel
private theorem c233 : checkRange 48300 100 = true := by decide +kernel
private theorem c234 : checkRange 48400 100 = true := by decide +kernel
private theorem c235 : checkRange 48500 100 = true := by decide +kernel
private theorem c236 : checkRange 48600 100 = true := by decide +kernel
private theorem c237 : checkRange 48700 100 = true := by decide +kernel
private theorem c238 : checkRange 48800 100 = true := by decide +kernel
private theorem c239 : checkRange 48900 100 = true := by decide +kernel
private theorem c240 : checkRange 49000 100 = true := by decide +kernel
private theorem c241 : checkRange 49100 100 = true := by decide +kernel
private theorem c242 : checkRange 49200 100 = true := by decide +kernel
private theorem c243 : checkRange 49300 100 = true := by decide +kernel
private theorem c244 : checkRange 49400 100 = true := by decide +kernel
private theorem c245 : checkRange 49500 100 = true := by decide +kernel
private theorem c246 : checkRange 49600 100 = true := by decide +kernel
private theorem c247 : checkRange 49700 100 = true := by decide +kernel
private theorem c248 : checkRange 49800 100 = true := by decide +kernel
private theorem c249 : checkRange 49900 100 = true := by decide +kernel

private lemma checkOne_all (j : ℕ) (hj1 : 25000 ≤ j) (hj2 : j < 50000) : checkOne j = true :=
  (merge_range (merge_range (merge_range (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 25000 c000)
    (merge_range (checkRange_sound 100 25100 c001)
    (checkRange_sound 100 25200 c002)))
    (merge_range (merge_range (checkRange_sound 100 25300 c003)
    (checkRange_sound 100 25400 c004))
    (merge_range (checkRange_sound 100 25500 c005)
    (checkRange_sound 100 25600 c006))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 25700 c007)
    (checkRange_sound 100 25800 c008))
    (merge_range (checkRange_sound 100 25900 c009)
    (checkRange_sound 100 26000 c010)))
    (merge_range (merge_range (checkRange_sound 100 26100 c011)
    (checkRange_sound 100 26200 c012))
    (merge_range (checkRange_sound 100 26300 c013)
    (checkRange_sound 100 26400 c014)))))
    (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 26500 c015)
    (checkRange_sound 100 26600 c016))
    (merge_range (checkRange_sound 100 26700 c017)
    (checkRange_sound 100 26800 c018)))
    (merge_range (merge_range (checkRange_sound 100 26900 c019)
    (checkRange_sound 100 27000 c020))
    (merge_range (checkRange_sound 100 27100 c021)
    (checkRange_sound 100 27200 c022))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 27300 c023)
    (checkRange_sound 100 27400 c024))
    (merge_range (checkRange_sound 100 27500 c025)
    (checkRange_sound 100 27600 c026)))
    (merge_range (merge_range (checkRange_sound 100 27700 c027)
    (checkRange_sound 100 27800 c028))
    (merge_range (checkRange_sound 100 27900 c029)
    (checkRange_sound 100 28000 c030))))))
    (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 28100 c031)
    (merge_range (checkRange_sound 100 28200 c032)
    (checkRange_sound 100 28300 c033)))
    (merge_range (merge_range (checkRange_sound 100 28400 c034)
    (checkRange_sound 100 28500 c035))
    (merge_range (checkRange_sound 100 28600 c036)
    (checkRange_sound 100 28700 c037))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 28800 c038)
    (checkRange_sound 100 28900 c039))
    (merge_range (checkRange_sound 100 29000 c040)
    (checkRange_sound 100 29100 c041)))
    (merge_range (merge_range (checkRange_sound 100 29200 c042)
    (checkRange_sound 100 29300 c043))
    (merge_range (checkRange_sound 100 29400 c044)
    (checkRange_sound 100 29500 c045)))))
    (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 29600 c046)
    (checkRange_sound 100 29700 c047))
    (merge_range (checkRange_sound 100 29800 c048)
    (checkRange_sound 100 29900 c049)))
    (merge_range (merge_range (checkRange_sound 100 30000 c050)
    (checkRange_sound 100 30100 c051))
    (merge_range (checkRange_sound 100 30200 c052)
    (checkRange_sound 100 30300 c053))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 30400 c054)
    (checkRange_sound 100 30500 c055))
    (merge_range (checkRange_sound 100 30600 c056)
    (checkRange_sound 100 30700 c057)))
    (merge_range (merge_range (checkRange_sound 100 30800 c058)
    (checkRange_sound 100 30900 c059))
    (merge_range (checkRange_sound 100 31000 c060)
    (checkRange_sound 100 31100 c061)))))))
    (merge_range (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 31200 c062)
    (merge_range (checkRange_sound 100 31300 c063)
    (checkRange_sound 100 31400 c064)))
    (merge_range (merge_range (checkRange_sound 100 31500 c065)
    (checkRange_sound 100 31600 c066))
    (merge_range (checkRange_sound 100 31700 c067)
    (checkRange_sound 100 31800 c068))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 31900 c069)
    (checkRange_sound 100 32000 c070))
    (merge_range (checkRange_sound 100 32100 c071)
    (checkRange_sound 100 32200 c072)))
    (merge_range (merge_range (checkRange_sound 100 32300 c073)
    (checkRange_sound 100 32400 c074))
    (merge_range (checkRange_sound 100 32500 c075)
    (checkRange_sound 100 32600 c076)))))
    (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 32700 c077)
    (checkRange_sound 100 32800 c078))
    (merge_range (checkRange_sound 100 32900 c079)
    (checkRange_sound 100 33000 c080)))
    (merge_range (merge_range (checkRange_sound 100 33100 c081)
    (checkRange_sound 100 33200 c082))
    (merge_range (checkRange_sound 100 33300 c083)
    (checkRange_sound 100 33400 c084))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 33500 c085)
    (checkRange_sound 100 33600 c086))
    (merge_range (checkRange_sound 100 33700 c087)
    (checkRange_sound 100 33800 c088)))
    (merge_range (merge_range (checkRange_sound 100 33900 c089)
    (checkRange_sound 100 34000 c090))
    (merge_range (checkRange_sound 100 34100 c091)
    (checkRange_sound 100 34200 c092))))))
    (merge_range (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 34300 c093)
    (checkRange_sound 100 34400 c094))
    (merge_range (checkRange_sound 100 34500 c095)
    (checkRange_sound 100 34600 c096)))
    (merge_range (merge_range (checkRange_sound 100 34700 c097)
    (checkRange_sound 100 34800 c098))
    (merge_range (checkRange_sound 100 34900 c099)
    (checkRange_sound 100 35000 c100))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 35100 c101)
    (checkRange_sound 100 35200 c102))
    (merge_range (checkRange_sound 100 35300 c103)
    (checkRange_sound 100 35400 c104)))
    (merge_range (merge_range (checkRange_sound 100 35500 c105)
    (checkRange_sound 100 35600 c106))
    (merge_range (checkRange_sound 100 35700 c107)
    (checkRange_sound 100 35800 c108)))))
    (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 35900 c109)
    (checkRange_sound 100 36000 c110))
    (merge_range (checkRange_sound 100 36100 c111)
    (checkRange_sound 100 36200 c112)))
    (merge_range (merge_range (checkRange_sound 100 36300 c113)
    (checkRange_sound 100 36400 c114))
    (merge_range (checkRange_sound 100 36500 c115)
    (checkRange_sound 100 36600 c116))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 36700 c117)
    (checkRange_sound 100 36800 c118))
    (merge_range (checkRange_sound 100 36900 c119)
    (checkRange_sound 100 37000 c120)))
    (merge_range (merge_range (checkRange_sound 100 37100 c121)
    (checkRange_sound 100 37200 c122))
    (merge_range (checkRange_sound 100 37300 c123)
    (checkRange_sound 100 37400 c124))))))))
    (merge_range (merge_range (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 37500 c125)
    (merge_range (checkRange_sound 100 37600 c126)
    (checkRange_sound 100 37700 c127)))
    (merge_range (merge_range (checkRange_sound 100 37800 c128)
    (checkRange_sound 100 37900 c129))
    (merge_range (checkRange_sound 100 38000 c130)
    (checkRange_sound 100 38100 c131))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 38200 c132)
    (checkRange_sound 100 38300 c133))
    (merge_range (checkRange_sound 100 38400 c134)
    (checkRange_sound 100 38500 c135)))
    (merge_range (merge_range (checkRange_sound 100 38600 c136)
    (checkRange_sound 100 38700 c137))
    (merge_range (checkRange_sound 100 38800 c138)
    (checkRange_sound 100 38900 c139)))))
    (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 39000 c140)
    (checkRange_sound 100 39100 c141))
    (merge_range (checkRange_sound 100 39200 c142)
    (checkRange_sound 100 39300 c143)))
    (merge_range (merge_range (checkRange_sound 100 39400 c144)
    (checkRange_sound 100 39500 c145))
    (merge_range (checkRange_sound 100 39600 c146)
    (checkRange_sound 100 39700 c147))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 39800 c148)
    (checkRange_sound 100 39900 c149))
    (merge_range (checkRange_sound 100 40000 c150)
    (checkRange_sound 100 40100 c151)))
    (merge_range (merge_range (checkRange_sound 100 40200 c152)
    (checkRange_sound 100 40300 c153))
    (merge_range (checkRange_sound 100 40400 c154)
    (checkRange_sound 100 40500 c155))))))
    (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 40600 c156)
    (merge_range (checkRange_sound 100 40700 c157)
    (checkRange_sound 100 40800 c158)))
    (merge_range (merge_range (checkRange_sound 100 40900 c159)
    (checkRange_sound 100 41000 c160))
    (merge_range (checkRange_sound 100 41100 c161)
    (checkRange_sound 100 41200 c162))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 41300 c163)
    (checkRange_sound 100 41400 c164))
    (merge_range (checkRange_sound 100 41500 c165)
    (checkRange_sound 100 41600 c166)))
    (merge_range (merge_range (checkRange_sound 100 41700 c167)
    (checkRange_sound 100 41800 c168))
    (merge_range (checkRange_sound 100 41900 c169)
    (checkRange_sound 100 42000 c170)))))
    (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 42100 c171)
    (checkRange_sound 100 42200 c172))
    (merge_range (checkRange_sound 100 42300 c173)
    (checkRange_sound 100 42400 c174)))
    (merge_range (merge_range (checkRange_sound 100 42500 c175)
    (checkRange_sound 100 42600 c176))
    (merge_range (checkRange_sound 100 42700 c177)
    (checkRange_sound 100 42800 c178))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 42900 c179)
    (checkRange_sound 100 43000 c180))
    (merge_range (checkRange_sound 100 43100 c181)
    (checkRange_sound 100 43200 c182)))
    (merge_range (merge_range (checkRange_sound 100 43300 c183)
    (checkRange_sound 100 43400 c184))
    (merge_range (checkRange_sound 100 43500 c185)
    (checkRange_sound 100 43600 c186)))))))
    (merge_range (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 43700 c187)
    (merge_range (checkRange_sound 100 43800 c188)
    (checkRange_sound 100 43900 c189)))
    (merge_range (merge_range (checkRange_sound 100 44000 c190)
    (checkRange_sound 100 44100 c191))
    (merge_range (checkRange_sound 100 44200 c192)
    (checkRange_sound 100 44300 c193))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 44400 c194)
    (checkRange_sound 100 44500 c195))
    (merge_range (checkRange_sound 100 44600 c196)
    (checkRange_sound 100 44700 c197)))
    (merge_range (merge_range (checkRange_sound 100 44800 c198)
    (checkRange_sound 100 44900 c199))
    (merge_range (checkRange_sound 100 45000 c200)
    (checkRange_sound 100 45100 c201)))))
    (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 45200 c202)
    (checkRange_sound 100 45300 c203))
    (merge_range (checkRange_sound 100 45400 c204)
    (checkRange_sound 100 45500 c205)))
    (merge_range (merge_range (checkRange_sound 100 45600 c206)
    (checkRange_sound 100 45700 c207))
    (merge_range (checkRange_sound 100 45800 c208)
    (checkRange_sound 100 45900 c209))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 46000 c210)
    (checkRange_sound 100 46100 c211))
    (merge_range (checkRange_sound 100 46200 c212)
    (checkRange_sound 100 46300 c213)))
    (merge_range (merge_range (checkRange_sound 100 46400 c214)
    (checkRange_sound 100 46500 c215))
    (merge_range (checkRange_sound 100 46600 c216)
    (checkRange_sound 100 46700 c217))))))
    (merge_range (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 46800 c218)
    (checkRange_sound 100 46900 c219))
    (merge_range (checkRange_sound 100 47000 c220)
    (checkRange_sound 100 47100 c221)))
    (merge_range (merge_range (checkRange_sound 100 47200 c222)
    (checkRange_sound 100 47300 c223))
    (merge_range (checkRange_sound 100 47400 c224)
    (checkRange_sound 100 47500 c225))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 47600 c226)
    (checkRange_sound 100 47700 c227))
    (merge_range (checkRange_sound 100 47800 c228)
    (checkRange_sound 100 47900 c229)))
    (merge_range (merge_range (checkRange_sound 100 48000 c230)
    (checkRange_sound 100 48100 c231))
    (merge_range (checkRange_sound 100 48200 c232)
    (checkRange_sound 100 48300 c233)))))
    (merge_range (merge_range (merge_range (merge_range (checkRange_sound 100 48400 c234)
    (checkRange_sound 100 48500 c235))
    (merge_range (checkRange_sound 100 48600 c236)
    (checkRange_sound 100 48700 c237)))
    (merge_range (merge_range (checkRange_sound 100 48800 c238)
    (checkRange_sound 100 48900 c239))
    (merge_range (checkRange_sound 100 49000 c240)
    (checkRange_sound 100 49100 c241))))
    (merge_range (merge_range (merge_range (checkRange_sound 100 49200 c242)
    (checkRange_sound 100 49300 c243))
    (merge_range (checkRange_sound 100 49400 c244)
    (checkRange_sound 100 49500 c245)))
    (merge_range (merge_range (checkRange_sound 100 49600 c246)
    (checkRange_sound 100 49700 c247))
    (merge_range (checkRange_sound 100 49800 c248)
    (checkRange_sound 100 49900 c249))))))))) j hj1 hj2

private lemma mod_eq_sub_one_of_dvd_add_one {a M : ℕ} (hM : 1 < M) (ha : 1 ≤ a)
    (hdvd : M ∣ a + 1) : a % M = M - 1 := by
  obtain ⟨t, ht⟩ := hdvd
  have ht1 : 1 ≤ t := by
    by_contra h0
    have : t = 0 := by omega
    rw [this, mul_zero] at ht
    omega
  have h1 : a = (M - 1) + M * (t - 1) := by
    have : M * t = M + M * (t - 1) := by
      conv_lhs => rw [show t = 1 + (t - 1) by omega]
      ring
    omega
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem h1_main : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro m hm1 hm2 hodd hp hdvd
  obtain ⟨j, hj⟩ := hodd
  have hmj : m = 2 * j + 1 := by omega
  have hj1 : 25000 ≤ j := by omega
  have hj2 : j < 50000 := by omega
  have hchk := checkOne_all j hj1 hj2
  simp only [checkOne] at hchk
  have heq_e : 4 * ((2 * j + 1) * (2 * j + 1) * ((2 * j + 1) * (2 * j + 1))) = 4 * m ^ 4 := by
    rw [hmj]
    ring
  have heq_p : 4 * (4 * m ^ 4) + 1 = (2 * m) ^ 4 + 1 := by ring
  rw [heq_e, heq_p] at hchk
  set e : ℕ := 4 * m ^ 4
  set p : ℕ := (2 * m) ^ 4 + 1
  have hp_big : 1697 < p := by
    have h1 : 50000 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 1697 < 16 * 50000 ^ 4 := by decide +kernel
    have h3 : p = 16 * m ^ 4 + 1 := by simp only [p]; ring
    omega
  have hexp : e < 2 ^ 69 := by
    have h1 : m ^ 4 ≤ 100000 ^ 4 := Nat.pow_le_pow_left hm2 4
    have h2 : 4 * 100000 ^ 4 < 2 ^ 69 := by decide +kernel
    omega
  have hp1 : 1 < p := by omega
  have hpp1 : 1 < p * p :=
    calc 1 < p := hp1
      _ = p * 1 := (mul_one p).symm
      _ ≤ p * p := Nat.mul_le_mul_left p (by omega)
  have h2e_ge1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
  have h4e_eq : 4 * e = p - 1 := by
    have : p = 4 * e + 1 := by simp only [p, e]; ring
    omega
  cases hsf : hasSmallFactor p smallPrimes
  · rw [hsf] at hchk
    cases hf1 : Nat.beq (powModAux p 69 2 e 1) (4 * e)
    · have hpow1 : powModAux p 69 2 e 1 = 2 ^ e % p := powModAux_eq_mod p 2 e hp1 hexp
      have hpdvd : p ∣ 2 ^ e + 1 := dvd_trans (dvd_pow_self p (by decide)) hdvd
      have hmod1 : 2 ^ e % p = p - 1 := mod_eq_sub_one_of_dvd_add_one hp1 h2e_ge1 hpdvd
      rw [hpow1, hmod1, ← h4e_eq] at hf1
      simp [Nat.beq_refl] at hf1
    · rw [hf1] at hchk
      cases hf2 : Nat.beq (powModAux (p * p) 69 2 e 1) (p * p - 1)
      · have hpow2 : powModAux (p * p) 69 2 e 1 = 2 ^ e % (p * p) :=
          powModAux_eq_mod (p * p) 2 e hpp1 hexp
        have hpdvd2 : p * p ∣ 2 ^ e + 1 := by simpa [sq] using hdvd
        have hmod2 : 2 ^ e % (p * p) = p * p - 1 := mod_eq_sub_one_of_dvd_add_one hpp1 h2e_ge1 hpdvd2
        rw [hpow2, hmod2] at hf2
        simp [Nat.beq_refl] at hf2
      · rw [hf2] at hchk
        exact Bool.noConfusion hchk
  · have hnotp : ¬ p.Prime :=
      hasSmallFactor_sound p smallPrimes (fun q hq => by
        have hb := smallPrimes_bounds q hq
        exact ⟨hb.1, by omega⟩) hsf
    exact hnotp hp

end OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 :=
  OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1.h1_main
