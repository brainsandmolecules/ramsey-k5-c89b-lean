module

public import RamseyK5.Cert.PsdT4_1
public import RamseyK5.Cert.PsdT4_1_S2

@[expose] public section

namespace C89bRamseyK5.Cert

theorem b4_1_psd_s4 : checkKroneckerPsdSlice 72 45 2528736594 72 1180591620717411303424 8 272 136 34 b4_1_fwd b4_1_qRows = true := by decide +kernel

end C89bRamseyK5.Cert
end
