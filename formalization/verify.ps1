param(
    [string]$LeanRoot = (Join-Path $PSScriptRoot '..\..\math\lean'),
    [switch]$Fresh,
    [switch]$LeanOnly
)
$ErrorActionPreference = 'Stop'
$base = (Resolve-Path -LiteralPath $LeanRoot).Path
$ml = Join-Path $base 'mathlib4'
$bin = Join-Path $base 'toolchain\bin'
$oldLean = $env:LEAN_PATH
$oldPath = $env:Path
Push-Location -LiteralPath $PSScriptRoot
try {
    $libs = @("$ml\.lake\build\lib\lean") + @(Get-ChildItem -Directory -LiteralPath "$ml\.lake\packages" | ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' })
    $env:LEAN_PATH = $libs -join [IO.Path]::PathSeparator
    $env:Path = $bin + [IO.Path]::PathSeparator + $oldPath
    & "$bin\lean.exe" --version
    if ($LASTEXITCODE -ne 0) { throw "Lean unavailable" }
    $digest = (Get-FileHash -Algorithm SHA256 -LiteralPath 'Complete.lean').Hash
    Write-Output "Complete.lean SHA256 $digest"
    if ($digest -ne 'B5755845E9ED7282BF383E71D195525828E6F1E6C3791756D8FBBB52A149C21A') {
        throw "Source differs from the checked version"
    }
    if (Select-String -LiteralPath 'Complete.lean' -Pattern '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b' -Quiet) {
        throw "Unexpected proof construct"
    }
    $report = & "$bin\lean.exe" -DwarningAsError=true Complete.lean
    $code = $LASTEXITCODE
    $report
    if ($code -ne 0) { throw "Lean failed" }
    $roots = @('Shallit.ternary','Shallit.no_patterns','Shallit.ferudun_window','Shallit.above','Shallit.classification',
        'SourceAudit.bridge','SourceAudit.exact_classification','SourceAudit.exact_negative','Circular.binary',
        'Circular.high','Circular.fixed_no','Circular.fixed_finite','Circular.fixed','Circular.universal',
        'Circular.infinite_no','Circular.empty_yes')
    foreach ($name in $roots) {
        if ("'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" -notin $report) {
            throw "Unexpected axiom report for $name"
        }
    }
    Write-Output "Verified source and all 16 axiom reports."
    if ($LeanOnly) { return }
    $proof = 'complete.ndjson'
    $config = 'nanoda.json'
    if ($Fresh) {
        if ($PSVersionTable.PSVersion -lt [version]'7.4') { throw "Use PowerShell 7.4+ for byte-preserving redirection" }
        $dir = Join-Path ([IO.Path]::GetTempPath()) ("Shallit38-" + [guid]::NewGuid().ToString('N'))
        New-Item -Path $dir -ItemType Directory | Out-Null
        $proof = Join-Path $dir 'complete.ndjson'
        Write-Output "Exporting a new proof to $proof"
        & "$bin\lean.exe" --run Frontend.lean Complete.lean > $proof 2> (Join-Path $dir 'frontend.log')
        if ($LASTEXITCODE -ne 0) { throw "Export failed. See $dir\frontend.log" }
        $cfg = Get-Content -Raw -LiteralPath 'nanoda.json' | ConvertFrom-Json
        $cfg.export_file_path = $proof
        $config = Join-Path $dir 'nanoda.json'
        $cfg | ConvertTo-Json -Depth 6 | Set-Content -LiteralPath $config -Encoding utf8
    } elseif ((Get-FileHash -LiteralPath $proof -Algorithm SHA256).Hash -ne '9D692116D16767A92FBB4DA4FA28E967E8980BB1E982FD772878B2E8BF6106BA') {
        throw "Archived proof differs from the checked version"
    }
    Write-Output ("Export SHA256 " + (Get-FileHash -Algorithm SHA256 -LiteralPath $proof).Hash)
    & "$bin\leanchecker.exe" --from-export $proof
    if ($LASTEXITCODE -ne 0) { throw "Lean kernel replay failed" }
    & "$bin\nanoda_bin.exe" $config
    if ($LASTEXITCODE -ne 0) { throw "Nanoda failed" }
    Write-Output "Both proof checkers accepted the export."
} finally {
    Pop-Location
    $env:LEAN_PATH = $oldLean
    $env:Path = $oldPath
}
