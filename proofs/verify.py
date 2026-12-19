"""Rebuild and audit the Lawrence oriented matroid results. Lean 4.19.0 on Linux."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, hashlib, os, re, shutil, subprocess, sys, zipfile
root=Path(__file__).resolve().parent
core='SAIL_Roudneff_Foundation_v0_1 Core Columns Search Grid'.split()
common='Matrix Tallies Statement Structure Extremal'.split()
native_base='Sweep Result GridCorollary'.split()
small_base=('Fast Replay Caps6 Case6x9 Case6x10 Caps7 Case7x10 Case7x11 Case7x12 '
            'Caps8 Case8x11 Case8x12 Case8x13 Kernel KernelCorollary').split()
induction=('Flow Ladder Endpoint Reverse Boards Realize Reflect Double Induct Theorem '
           'Fibers Multiplicity AllSizes Formula').split()
equiv='Signed Choices Preserve Ordered Mirror Initial Normalize Classes Labels Examples'.split()
standard={'propext','Classical.choice','Quot.sound'}
oracle='Lean.ofReduceBool'
def need(ok,why):
    if not ok: raise SystemExit('FAIL '+why)
def tell(s):print(s,flush=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
base = 'SAIL_Roudneff_Foundation_v0_1'
basic = 'Paths Eliminate Circuits LawrenceOM UniformOM OMScore OMExample'.split()
extension = 'TransportOM ActionsOM Dictionary MatroidResult'.split()
checks = ('path_elimination path_iff minimal eliminate lawrence_axioms support_realized '
          'lawrence_independent lawrence_uniform lawrence_rank switch_family balanced_iff '
          'qualifying_iff abstract_score Example.worked Example.first_three Example.fails_elimination').split()
more = ('Equivalent.trans Equivalent.uniform Equivalent.score_eq Moves.laws reoriented_axioms '
        'moves_iff equivalent_iff fixed_iff IsLawrence.laws IsLawrence.uniform '
        'from_classification abstract_extrema').split()
def modules(small): return core+common+(small_base if small else native_base)+induction+equiv

def build(d,small,mods,jobs,negative):
    env=os.environ.copy()
    env['LEAN_PATH']='.'
    def call(*cmd,bad=False):
        p=subprocess.run(cmd,cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
        s=p.stdout
        if bad:
            need(p.returncode!=0 and 'is false' in s and 'error:' in s and 'decide' in s,
                'wrong negative test outcome\n'+s[:1200])
        else: need(not p.returncode and 'sorryAx' not in s and 'error:' not in s,' '.join(cmd)+'\n'+s[:2500])
        return s
    version=call('lean','--version').strip()
    tell(version)
    need('version 4.19.0,' in version,'Lean 4.19.0 required')
    report={}
    lean=['lean','-t','0','-s','65536','-j',str(jobs)]
    for m in mods:
        tell('Checking '+m)
        flags=[]
        if m=='Sweep':
            call('leanc','-shared','-o','libGrid.so',*[n+'.o' for n in core])
            flags+=['--plugin=./libGrid.so']
        if m in core and not small:flags+=['-c',m+'.c']
        log=call(*lean,*flags,'-o',m+'.olean',m+'.lean')
        if m in core and not small:call('leanc','-DLEAN_EXPORTING','-O3','-fPIC','-c',m+'.c','-o',m+'.o')
        for th,raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log):
            deps={s.strip() for s in raw.split(',')}
            need(deps<=standard|(set() if small else {oracle}),'extra dependency '+th)
            if m in equiv or th.endswith('.all_sizes'):
                key=th.split('.')[-1]
                need((oracle in deps)==(not small and key in {'two_classes','all_sizes'}),'unexpected native boundary '+th)
                report[key]=deps
                tell(th+'    ['+', '.join(sorted(deps))+']')
    expected=('trans from_cross score choices board_iff reorient reversal initial_iso board_toggle '
              'normalize_to flat_to_standard single_to_standard classify_from_ranking same_class '
              'two_classes lift_bijection ordered_catalog demo_iso demo_fixed_impossible both_sides demo_distinct').split()
    if 'AllSizes' in mods:expected+=['all_sizes']
    need(all(k in report for k in expected),'missing audit '+str(set(expected)-set(report)))
    if negative:
        tests=[
            ('incorrect inverse label',
             'example : mirror 4 (mirror 4 1) = 2 := by decide +kernel'),
            ('wrong active bit after reversing the first four labels',
             'example : board positive 1 3 = board demo 1 3 := by decide +kernel'),
            ('switching an unrelated column',
             'example : board demo 1 2 = true := by decide +kernel')]
        for i,(label,wrong) in enumerate(tests):
            dest='FalseCheck'+str(i)+'.lean'
            (d/dest).write_text('import Examples\nopen SAIL.Lawrence SAIL.Lawrence.Finite.Long.Signed\n'+wrong+'\n',encoding='utf-8')
            call(*lean,dest,bad=True)
            tell('PASS rejected '+label)
    tell('PASS '+('kernel-only ranks 6 through 8' if small else 'ranks 6 through 17')+' for all label counts in scope')
def check_new(d,mode,jobs,negative):
    env=os.environ.copy()
    env['LEAN_PATH']='.'
    def run(args,bad=False):
        p=subprocess.run(args,cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
        out=p.stdout
        if bad:
            need(p.returncode!=0 and 'is false' in out and 'error:' in out and 'decide' in out,out[:2000])
        else:
            need(p.returncode==0 and 'sorryAx' not in out and 'error:' not in out,' '.join(args)+'\n'+out[:3000])
        return out
    version=run(['lean','--version']).strip()
    tell(version)
    need('version 4.19.0,' in version,'use Lean 4.19.0')
    cmd=['lean','-t','0','-s','65536','-j',str(jobs)]
    mods=([base] if mode=='foundation' else [])+basic+([] if mode=='foundation' else extension)
    seen=set()
    for m in mods:
        tell('Checking '+m)
        log=run(cmd+['-o',m+'.olean',m+'.lean'])
        for th,raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log):
            deps={s.strip() for s in raw.split(',')}
            native=mode=='full' and th=='SAIL.Lawrence.OM.abstract_extrema'
            need(deps<=standard|({oracle} if native else set()),'unexpected dependency '+th)
            need((oracle in deps)==native,'unexpected evaluation boundary '+th)
            if m!=base:
                seen.add(th.removeprefix('SAIL.Lawrence.OM.'))
                tell(th+'    ['+', '.join(sorted(deps))+']')
    required=set(checks+([] if mode=='foundation' else more))
    need(required<=seen,'missing theorem audits '+str(sorted(required-seen)))
    if negative:
        tests=[('wrong sign on the shared label','X 1 = Y 1'),
               ('retaining the eliminated label','Z 1 = some true'),
               ('inventing a sign on the surviving label 2','Z 2 = some false')]
        for i,(label,wrong) in enumerate(tests):
            dest='FalseAxiomCheck'+str(i)+'.lean'
            (d/dest).write_text('import OMExample\nopen SAIL.Lawrence.OM.Example\nexample : '+wrong+' := by decide +kernel\n')
            run(cmd+[dest],bad=True)
            tell('PASS rejected '+label)
    tell('PASS '+str(len(required))+' audited results, '+mode+' route')

def source_tree(d,mode):
    base_dir=root/('kernel' if mode=='kernel' else 'lean')
    names=([base] if mode=='foundation' else modules(mode=='kernel'))+basic+([] if mode=='foundation' else extension)
    if mode!='foundation':
        need(set(names)=={f.stem for f in base_dir.glob('*.lean')},'Lean source inventory')
    for name in names:
        p=base_dir/(name+'.lean')
        code=re.sub(r'(?s)/-.*?-/','',p.read_text(encoding='utf-8'))
        code=re.sub(r'--[^\n]*','',code)
        need(not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|sorryAx)\b',code),'proof shortcut '+p.name)
        if mode!='full' or name in basic+extension:
            need('native_decide' not in code and oracle not in code,'unexpected compiled decision '+p.name)
        shutil.copyfile(p,d/p.name)
    shutil.copyfile(base_dir/'lean-toolchain',d/'lean-toolchain')
    tell('PASS '+str(len(names))+' sources, '+mode)
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    g=ap.add_mutually_exclusive_group()
    g.add_argument('--kernel',action='store_true')
    g.add_argument('--foundation',action='store_true')
    ap.add_argument('--jobs',type=int,default=1)
    ap.add_argument('--negative',action='store_true')
    a=ap.parse_args()
    need(a.jobs>0,'job count')
    for line in (root/'SOURCE_SHA256SUMS').read_text().splitlines():
        digest,path=line.split('  ',1)
        need(sha(root/path)==digest,'source hash '+path)
    mode='kernel' if a.kernel else ('foundation' if a.foundation else 'full')
    with TemporaryDirectory(prefix='sail_matroid_') as td:
        d=Path(td)
        source_tree(d,mode)
        if not a.foundation:
            build(d,a.kernel,modules(a.kernel),a.jobs,a.negative)
        check_new(d,mode,a.jobs,a.negative)
