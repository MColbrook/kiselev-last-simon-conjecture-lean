#!/usr/bin/env python3
"""Run and record actual checks against one unchanged set of Lean inputs."""
from pathlib import Path
import os,json,hashlib,datetime,subprocess,sys,time
sys.dont_write_bytecode=True
from check_inputs import guarded_inputs
root=Path(__file__).resolve().parents[1]
os.chdir(root)
for d in ['verification','.tmp','.cache']: (root/d).mkdir(exist_ok=True)
os.environ['TMPDIR']=str(root/'.tmp')
os.environ['XDG_CACHE_HOME']=str(root/'.cache')
os.environ['MATHLIB_CACHE_DIR']=str(root/'.cache'/'mathlib')
os.environ['RAYON_NUM_THREADS']='8'
os.environ['PYTHONDONTWRITEBYTECODE']='1'
def utc(): return datetime.datetime.now(datetime.timezone.utc).isoformat()
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
guard=guarded_inputs
steps=[
 ('environment',[sys.executable,'scripts/record_environment.py']),
 ('lake-build',['lake','build']),
 ('axioms',['lake','env','lean','AxiomReport.lean']),
 ('comparator',['bash','scripts/verify-comparator.sh']),
 ('source-audit',[sys.executable,'scripts/audit_sources.py']),
 ('metadata',[sys.executable,'scripts/validate_metadata.py'])]
report={'scope':'All52 declarations listed in comparator.json: full counterexample/refinement, essential spectra and isolated eigenvalues, general spectral criteria, actual whole-line Floquet, full gap geometry, literal formulas and supporting results; see RESULTS.md for exact domains and historical exclusions',
        'cwd':str(root),'started_utc':utc(),'input_hashes':guard(),'steps':[]}
for name,args in steps:
    print('START '+name+' '+utc(),flush=True)
    log=root/'verification'/(name+'.log' if name!='source-audit' else 'source-audit.json')
    start=time.monotonic()
    with log.open('w',encoding='utf-8') as out:
        p=subprocess.run(args,stdout=out,stderr=subprocess.STDOUT,cwd=root)
    row={'name':name,'command':args,'exit_code':p.returncode,'elapsed_seconds':round(time.monotonic()-start,3),
         'output':log.relative_to(root).as_posix(),'output_sha256':sha(log)}
    report['steps'].append(row)
    print('END '+name+' EXIT='+str(p.returncode),flush=True)
    if p.returncode:
        print('\n'.join(log.read_text(errors='replace').splitlines()[-30:]),flush=True)
        break
report['finished_utc']=utc()
report['inputs_unchanged']=(guard()==report['input_hashes'])
report['passed']=(len(report['steps'])==len(steps) and all(x['exit_code']==0 for x in report['steps']) and report['inputs_unchanged'])
(root/'verification'/'run-receipt.json').write_text(json.dumps(report,indent=2)+'\n')
print('INPUTS_UNCHANGED='+str(report['inputs_unchanged']),flush=True)
print('CHECK_SUITE_PASS='+str(report['passed']),flush=True)
raise SystemExit(not report['passed'])
