#!/usr/bin/env python3
"""Summarize actual successful checks without changing any guarded input."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
result = subprocess.run(
    [sys.executable, str(root / 'scripts/verify_receipt.py')], cwd=root,
    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
(root / 'verification/final-receipt-check.log').write_text(result.stdout, encoding='utf-8')
assert result.returncode == 0, result.stdout
read = lambda name: (root / name).read_text(encoding='utf-8-sig')
receipt = json.loads(read('verification/run-receipt.json'))
audit = json.loads(read('verification/source-audit.json'))
config = json.loads(read('comparator.json'))
n = len(config['theorem_names'])
assert n == 52
assert receipt['passed'] and receipt['inputs_unchanged'] and len(receipt['steps']) == 6
assert all(step['exit_code'] == 0 for step in receipt['steps'])
comparator = read('verification/comparator.log')
count = re.search(r'con-ron: accepted (\d+) declarations \(--verified\)', comparator)
assert count, 'Missing verified declaration count'
accepted = ['con-ron kernel accepts the solution', 'nanoda kernel accepts the solution',
            'Lean default kernel accepts the solution', 'Your solution is okay!']
assert all(message in comparator for message in accepted)
reports = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
                     read('verification/axioms.log'))
assert len(reports) == n
assert {name for name, _ in reports} == set(config['theorem_names'])
for name, axioms in reports:
    actual = {a.strip() for a in axioms.split(',') if a.strip()}
    expected = {'propext'} if name.endswith('.period_succ') else {
        'propext', 'Classical.choice', 'Quot.sound'}
    assert actual == expected, (name, actual)
assert audit['passed'] and audit['axiom_report_count'] == n
assert audit['compared_theorem_count'] == n
assert audit['paper_claims_axiom_report_count'] == 8
excluded = [
    'Complete cited historical results C01-C07, including the external L1 stability theorem used in the sharpness interpretation.',
    'The complete external Last-Simon liminf characterization and original averaged-measure construction C08/C09; independent checked arguments prove the full paper-specific Lemmas2.1/2.2 and Proposition2.3.',
    'Nonmathematical declarations of the externally cited manuscript.',
    'Human peer review of the Lean proof implementations, public publication, Palomar registration and Palomar acceptance.'
]
scope = (
    'Theorem1.1 and Remark4.1 with the same actual potentials, all fixed boundaries and caps; '
    'essential bands and isolated finite eigenvalues; full general Lemmas2.1/2.2 and Proposition2.3; '
    'actual whole-line Floquet spectrum and gap components at every real energy; every-gap uniform '
    'geometry and adjacent-gap separation; literal C-infinity complex phase, arcsine and signed '
    'hyperbolic formulas; infinite products and spatial means. See RESULTS.md for exact domains '
    'and quantifiers. Historical results are excluded as listed below.')
status = {
    'passed': True, 'selected_theorems': n,
    'guarded_inputs': len(receipt['input_hashes']), 'source_files': len(audit['sources']),
    'additional_block_variation_axiom_reports': 8,
    'scope': scope, 'lean': 'leanprover/lean4:v4.35.0',
    'compiler_commit': 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc',
    'mathlib_commit': '56a005855ea17e0b0958f73ec801ae140b0a1679',
    'con_ron_verified_declarations': int(count.group(1)),
    'accepted_kernels': ['con-ron --verified', 'NanoDa', 'Lean default'],
    'permitted_axioms': config['permitted_axioms'],
    'input_hashes': {key: receipt['input_hashes'][key] for key in [
        'Challenge.lean', 'Solution.lean', 'ACInstability/SubmissionDefinitions.lean']},
    'run_receipt_sha256': hashlib.sha256((root / 'verification/run-receipt.json').read_bytes()).hexdigest(),
    'finished_utc': receipt['finished_utc'], 'exclusions': excluded,
}
(root / 'verification/final-status.json').write_text(
    json.dumps(status, indent=2) + '\n', encoding='utf-8')
lines = [f'# Final verification: {n} selected statements', '',
    f"All six checks passed against one unchanged set of {status['guarded_inputs']} guarded inputs. The complete repository input set also passed a separate receipt check.",
    '', scope, '', '| Check | Actual exit | Seconds | Output |',
    '|---|---:|---:|---|']
for step in receipt['steps']:
    name = Path(step['output']).name
    lines.append(f"| {step['name']} | {step['exit_code']} | {step['elapsed_seconds']} | [{name}]({name}) |")
lines += ['', f'Strict Comparator accepted all {n} statements. con-ron accepted '
    f"**{status['con_ron_verified_declarations']:,} declarations in `--verified` mode**; "
    "NanoDa and Lean's default kernel also accepted the solution. Actual output:", '',
    '```text', count.group(0), *accepted, '```', '',
    f'All {n} selected `#print axioms` reports are retained in [axioms.log](axioms.log). '
    f'`period_succ` uses only `propext`; the other {n-1} use `propext`, `Classical.choice` '
    'and `Quot.sound`. No solution proof hole, unproved custom axiom or native-execution trust '
    f'supports these results. Challenge has {n} intentional statement holes and is not imported by Solution.', '',
    'Eight additional literal block and variation identities are built and axiom-audited by `PaperClaims.lean`; their actual reports are in [lake-build.log](lake-build.log).', '',
    f"Lean: `{status['lean']}`, compiler `{status['compiler_commit']}`. Mathlib: "
    f"`{status['mathlib_commit']}`; every transitive package is pinned in the manifest. "
    '[environment.log](environment.log) records executable hashes and dependency integrity. '
    '[metadata.log](metadata.log) records validator versions.', '',
    'Actual complete commands from the project root:', '', '```sh',
    'python3 scripts/verify.py', 'python3 scripts/verify_receipt.py',
    'python3 scripts/generate_final_status.py', '```', '',
    'Exact per-stage commands, times and input/output hashes are in '
    '[run-receipt.json](run-receipt.json). [COMMANDS.md](COMMANDS.md) records the environment. '
    f"The receipt finished at `{receipt['finished_utc']}`. "
    '[final-receipt-check.log](final-receipt-check.log) retains the separate receipt-check output.', '',
    'Matthew J. Colbrook checked the translation from the manuscript to the Lean statements. '
    'Separate statement, proof and clarity reviews are **AI reviews**, with authorship '
    'exclusions and frozen hashes in [reviews/README.md](../reviews/README.md). Kernel checking '
    'and exported-proof replay are separate mechanical evidence.', '',
    'The following were not verified or performed:', '']
lines += ['- ' + item for item in excluded]
lines += ['', 'These generated reports do not amend any frozen statement, proof or review input.']
(root / 'verification/FINAL_STATUS.md').write_text('\n'.join(lines) + '\n', encoding='utf-8')
print(json.dumps(status, indent=2))
