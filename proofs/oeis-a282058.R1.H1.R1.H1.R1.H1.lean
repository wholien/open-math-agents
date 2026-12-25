import OMAReductions.R_oeis_a282058_R1_H1_R1_H1_R1

-- Credit: @wholien
open OMA.S_oeis_a282058

-- Each odd input has a triangular index and two odd-square indices.
private def row (n : ℕ) := (0x10210aaa0e66100210010e650aa90c4d0c2e0e0a0e290e620e610c6a0e460c2d088e0e450aa60c0d08510aa50e2600160e410e250e060aa20aa10e050c660e220e210c6500150e020e010c0a0a860c620c610a850c460a0d084e0c4508890a820a810a4a0c260c420c410c250c06066d080e0c0508860c220c2108850a290c02001200000a46088208810a4500000000060e00110a260a420a410a250a06060d042e0a0508290a220a21064a08460a020a0108450666040d020e0665082608420841000e080606620661080506460822000d0645000008020801040a06260642064106250606000000000605022906220621000a000a060206010425040600090000040502260422042102250206040204010205000600060221000500050202020100000000000200020001 >>> (16*(n/2))) % 65536

set_option maxRecDepth 4096 in
private theorem checked : ∀ n ≤ 300, n%2 = 1 → n%3 ≠ 1 → n ∉ known →
    let k := row n % 32; let a := row n / 32 % 16; let b := row n / 512
    n = k*(k+1)/2 ∨ n = k*(k+1)/2 + (2*a+1)^2 + (2*b+1)^2 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a282058_R1_H1_R1_H1_R1.H1 := by
  intro n hi odd h3 nt nk
  rcases checked n hi (Nat.odd_iff.mp odd) h3 nk with tri | sum
  · exact (nt ⟨_,tri⟩).elim
  · exact ⟨_,_,_,sum⟩
