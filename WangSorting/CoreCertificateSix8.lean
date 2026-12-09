import WangSorting.CoreCertificateDihedral

namespace WangSorting.CoreCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

/-- All cyclic/reflected radius-six representatives for 8 runs of sizes at most 3. -/
theorem six_table_8 : check (representativeGood 6 3) 3 [] 8 = true := by decide +kernel

end WangSorting.CoreCertificate
