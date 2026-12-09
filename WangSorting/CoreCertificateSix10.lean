import WangSorting.CoreCertificateDihedral

namespace WangSorting.CoreCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

/-- All cyclic/reflected radius-six representatives for 10 runs of sizes at most 2. -/
theorem six_table_10 : check (representativeGood 6 2) 2 [] 10 = true := by decide +kernel

end WangSorting.CoreCertificate
