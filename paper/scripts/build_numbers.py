#!/usr/bin/env python3
"""Verify the exported numeric inputs and regenerate the competition tables.

No training/inference is performed. Existing vendored bytes must match their
recorded hashes. Percent-valued CSV fields stay in percent; deltas are pp.
"""
from __future__ import annotations
import hashlib, json, re
from pathlib import Path
import numpy as np
import pandas as pd

PAPER = Path(__file__).resolve().parents[1]
DATA = PAPER / "data"
INPUTS = json.loads((DATA/"source_manifest.json").read_text())["inputs"]

def verify():
    for entry in INPUTS:
        if hashlib.sha256((PAPER/entry["path"]).read_bytes()).hexdigest()!=entry["sha256"]:
            raise RuntimeError("Input integrity failure: "+entry["path"])

def load():
    return (pd.read_csv(DATA/'audit_20261116/seed_metrics.csv'),pd.read_csv(DATA/'audit_20261108/seed_metrics.csv'),pd.read_csv(DATA/'audit_20261108/contrasts.csv'),pd.read_csv(DATA/'audit_20261108/game24_seeds.csv'))

def summary(values):
    a=np.asarray(values,dtype=float)
    assert len(a)>0 and np.isfinite(a).all()
    return dict(n=len(a),mean=float(a.mean()),sd=float(a.std(ddof=1)) if len(a)>1 else None,min=float(a.min()),max=float(a.max()))

def select(old,cohort,spec):
    d=old[(old.cohort==cohort)&(old.spec.str.strip()==spec)].copy().sort_values('seed')
    assert d.seed.is_unique
    return d

def derive():
    new,old,contrasts,game=load()
    out={'units':'percent for accuracy, percentage points for effects; SD is sample SD (ddof=1)','snapshot':'20261116T025252Z','strict_protocol':False,'m1b_gate':'inconclusive','arms':{},'contrasts':{},'readout':{},'maze':{},'game24':{}}
    for key,spec in [('Wta','ft_rf_e0'),('Random','ft_rf_e0_rand'),('Mean','ft_rf_e0_mean_ck')]:
        d=select(old,'v6_M1a',spec); assert len(d)==5
        out['arms']['MOneA'+key]=summary(d.k1_chain0)
    for key,arm in [('Wta','r_rf'),('Random','r_rf_rand'),('Mean','r_rf_mean_ck')]:
        d=new[new.arm==arm].sort_values('seed'); assert len(d)==3
        out['arms']['MOneB'+key]=summary(d.k1_chain0)
        for col in ['k1_chain0','k8_chain0','k8_q_select','k8_any','fresh_examples','train_wall_h','ro_fixed_chain0','ro_x2_chain0','x2_minus_fixed_pp','ro_x2_steps']:
            out['arms']['MOneB'+key+''.join(x.title() for x in col.split('_'))]=summary(d[col])
        for _,r in d.iterrows():
            out['readout'][r.run_id]={'arm':arm,'seed':int(r.seed),'fixed':float(r.ro_fixed_chain0),'x2':float(r.ro_x2_chain0),'delta':float(r.ro_x2_chain0-r.ro_fixed_chain0),'x2_q':float(r.ro_x2_q),'x2_any':float(r.ro_x2_any),'mean_steps':float(r.ro_x2_steps)}
    for macro,contrast in [('MOneARandom','M1a_random'),('MOneAMean','M1a_mean'),('EOne','E1'),('ESix','E6'),('ETwoKEight','E2_K8'),('Exposure','exposure')]:
        d=contrasts[contrasts.contrast==contrast].sort_values('seed')
        assert np.allclose(d.arm-d.base,d.delta_pp,atol=1e-8)
        out['contrasts'][macro]=dict(**summary(d.delta_pp),paired=True,treated=summary(d.arm),control=summary(d.base),seeds=d.seed.astype(int).tolist())
    cont=select(old,'lab3090_e2e6_20261024','r1_rf_cont'); base=select(old,'local_reference','r1_rf')
    paired=cont.merge(base,on='seed',suffixes=('_a','_b'),validate='one_to_one')
    out['contrasts']['ETwoKOne']=dict(**summary(paired.k1_chain0_a-paired.k1_chain0_b),paired=True,treated=summary(paired.k1_chain0_a),control=summary(paired.k1_chain0_b),seeds=paired.seed.astype(int).tolist())
    out['contrasts']['ETwoCollapse']=dict(**summary(cont.val_final-cont.val_peak),paired=False,metric='validation final minus peak; repair requires each >= -5 pp')
    for key in ['Random','Mean']:
        a=out['arms']['MOneBWta'];b=out['arms']['MOneB'+key]
        out['contrasts']['MOneB'+key]={'n_treated':3,'n_control':3,'mean':a['mean']-b['mean'],'sd':None,'paired':False,'descriptive_se':float(np.hypot(a['sd'],b['sd'])/np.sqrt(3))}
    for spec,key in [('mz_r8','Refill'),('mz_trm','Trm')]:
        d=select(old,'v5_M4',spec);assert len(d)==3
        for col in ['k1_chain0','k8_chain0','k8_q_select','k8_any']:
            if d[col].notna().all(): out['maze'][key+''.join(x.title() for x in col.split('_'))]=summary(d[col])
    for (spec,k),g in game.groupby(['spec','K']):
        out['game24'][f'{spec}:K{k}']={m:summary(g[m]) for m in ['strict_first','Verifier_at_K']}
    # Retain every seed-valued row used in the paper, including source-specific n.
    records=[]
    for cohort,specs in [('v6_M1a',['ft_rf_e0','ft_rf_e0_rand','ft_rf_e0_mean_ck']),('v5_M4',['mz_r8','mz_trm'])]:
        for spec in specs:
            for _,r in select(old,cohort,spec).iterrows():
                records.append({'cohort':cohort,'arm':spec,'seed':int(r.seed),'k1_chain0':r.k1_chain0,'k8_chain0':r.k8_chain0,'k8_q_select':r.k8_q_select,'k8_any':r.k8_any,'fresh_examples':r.fresh_examples,'train_gpu':r.train_gpu,'test_host':r.test_host})
    for _,r in new.iterrows():
        records.append({'cohort':'v6_M1b_20261116','arm':r.arm,'seed':int(r.seed),'k1_chain0':r.k1_chain0,'k8_chain0':r.k8_chain0,'k8_q_select':r.k8_q_select,'k8_any':r.k8_any,'fresh_examples':r.fresh_examples,'train_gpu':r.train_gpu,'test_host':r.test_host})
    pd.DataFrame(records).to_csv(DATA/'per_seed_results.csv',index=False)
    (DATA/'computed_numbers.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    return out

def pm(s): return f"{s['mean']:.2f} $\\pm$ {s['sd']:.2f}" if s['sd'] is not None else f"{s['mean']:.2f}"
def table(caption,label,cols,rows,alignment):
    rows=[re.sub(r'(?<=[ &])-(?=\d)','$-$',r) for r in rows]
    return '\n'.join([r'\begin{table}[t]',r'\centering',r'\small',r'\setlength{\tabcolsep}{3.5pt}',r'\caption{'+caption+'}',r'\label{'+label+'}',r'\begin{tabular}{'+alignment+'}',r'\toprule',cols+r' \\',r'\midrule',*rows,r'\bottomrule',r'\end{tabular}',r'\end{table}',''])

DIGIT_WORDS={'0':'Zero','1':'One','2':'Two','3':'Three','4':'Four','5':'Five','6':'Six','7':'Seven','8':'Eight','9':'Nine'}
def tex_name(key):
    """LaTeX control words are letters only; spell each digit (K1 -> KOne, Chain0 -> ChainZero)."""
    return ''.join(DIGIT_WORDS.get(c,c) for c in key)

def derived_macros():
    """Numbers quoted from data/derived; each sentence-level claim is asserted here first."""
    d=DATA/'derived'; m={}
    pool=pd.read_csv(d/'fromscratch_pool_scaling.csv')
    win,ctrl=pool[pool.rule=='winner'],pool[pool.rule!='winner']
    for k in (1,2):
        assert win[win.K==k].q_select.min()<=ctrl[ctrl.K==k].q_select.max()
    for k in (4,8,16,32):
        assert win[win.K==k].q_select.min()>ctrl[ctrl.K==k].q_select.max(),k
    m['PoolWinnerMinQFour']=f"{win[win.K==4].q_select.min():.2f}"; m['PoolControlMaxQFour']=f"{ctrl[ctrl.K==4].q_select.max():.2f}"
    for rule,name in [('winner','Winner'),('random','Random'),('mean','Mean')]:
        r=pool[(pool.rule==rule)&(pool.K==32)]; m['PoolQThirtyTwo'+name]=f"{r.q_select.mean():.2f}"
        c=pool[pool.rule==rule].groupby('K').chain0.mean(); m['PoolChainZeroRange'+name]=f"{c.min():.2f}--{c.max():.2f}"
        assert c.max()-c.min()<1, rule
        qm=pool[pool.rule==rule].groupby('K').q_select.mean(); assert qm.is_monotonic_increasing, rule
    val=pd.read_csv(d/'fromscratch_validation.csv')
    w2=val[(val.rule=='winner')&(val.seed==2)].set_index('update')
    peak=int(w2.chain0.idxmax()); assert peak==48828
    m['ValWinnerTwoPeak']=f"{w2.chain0.max():.2f}"; m['ValWinnerTwoPeakUpdate']=f"{peak:,}".replace(',','{,}')
    m['ValWinnerTwoFinal']=f"{w2.chain0.iloc[-1]:.2f}"; m['ValWinnerTwoQEightFinal']=f"{w2.q8.iloc[-1]:.2f}"
    maze=pd.read_csv(d/'maze_pool_scaling.csv').groupby('K').mean(numeric_only=True)
    assert int(maze.q_select.idxmax())==8 and maze['any'].is_monotonic_increasing
    m['MazeQEightMean']=f"{maze.loc[8,'q_select']:.2f}"; m['MazeAnyThirtyTwoMean']=f"{maze.loc[32,'any']:.2f}"
    m['MazeAnyEightMean']=f"{maze.loc[8,'any']:.2f}"; m['MazeQThirtyTwoMean']=f"{maze.loc[32,'q_select']:.2f}"
    h=json.loads((d/'dwell_intervals.json').read_text(encoding='utf-8'))['hazard']
    s3=h['s3_final']; m['HazardDegradedSix']=f"{s3['pct'][5]:.2f}"; m['HazardDegradedSixLo']=f"{s3['lo'][5]:.2f}"; m['HazardDegradedSixHi']=f"{s3['hi'][5]:.2f}"
    assert sum(h['s2_final']['esc'])==0
    m['HazardHealthyFourMax']=f"{max(h['s4_final']['pct']):.2f}"
    new=pd.read_csv(DATA/'audit_20261116/seed_metrics.csv'); old=pd.read_csv(DATA/'audit_20261108/seed_metrics.csv'); old['spec']=old.spec.str.strip()
    deltas=[(r.arm,round(r.ro_x2_chain0-r.ro_fixed_chain0,2)) for r in new.itertuples()]
    for cohort,spec in [('core4090_20261024','r_rf'),('v5_M4','mz_r8')]:
        x=old[(old.cohort==cohort)&(old.spec==spec)]; assert len(x) in (3,5)
        deltas+=[(spec,round(a-b,2)) for a,b in zip(x.readout_x2_chain0,x.readout_fixed_chain0)]
    near=[d for d in deltas if abs(d[1])<=0.2]; above=[d for d in deltas if d[1]>1]; below=[d for d in deltas if d[1]<-0.5]
    assert len(near)+len(above)+len(below)==len(deltas)==17 and all(a=='r_rf_mean_ck' for a,_ in below)
    for coh,name in [('local_reference','Prelim'),('core4090_20261024','Repeat')]:
        x=old[(old.cohort==coh)&(old.spec=='r_rf')]; assert len(x)==5
        m['BaseRefill'+name]=f"{x.k1_chain0.mean():.2f}"; m['BaseRefill'+name+'SD']=f"{x.k1_chain0.std(ddof=1):.2f}"
        m['BaseRefill'+name+'QEight']=f"{x.k8_q_select.mean():.2f}"
    # Game-of-24 splits are drawn per seed, so only seed 0 shares a test set between CoRe and TRM.
    g24=pd.read_csv(DATA/'audit_20261108/game24_seeds.csv',encoding='utf-8-sig'); g24['spec']=g24.spec.str.strip()
    gc=g24[(g24.spec=='g16_compact')&(g24.seed==0)&(g24.K==1)]; gt=g24[(g24.spec=='trm_g24')&(g24.seed==0)&(g24.K==1)]
    assert len(gc)==1 and len(gt)==1 and int(gc.test_n.iloc[0])==int(gt.test_n.iloc[0])==409
    m['GameSeedZeroCoreFirst']=f"{gc.strict_first.iloc[0]:.2f}"; m['GameSeedZeroTrmFirst']=f"{gt.strict_first.iloc[0]:.2f}"
    assert gc.strict_first.iloc[0]>gt.strict_first.iloc[0]
    for stem,name in [('s3_final','Degraded'),('s2_final','Healthy')]:
        p=tau_paired(stem); m['TauZeroGain'+name]=str(p['gain']); m['TauZeroLoss'+name]=str(p['loss'])
        m['TauZeroNet'+name]=f"{p['net']:+.2f}"; m['TauZeroSE'+name]=f"{p['se']:.2f}"
        assert abs(p['net']-100*(p['gain']-p['loss'])/1024)<1e-9
    m['ReadoutRunsTotal']=str(len(deltas)); m['ReadoutRunsNearZero']=str(len(near)); m['ReadoutRunsAboveOne']=str(len(above)); m['ReadoutRunsBelowHalf']=str(len(below))
    z=np.load(DATA/'mechanism/parameter_landscape.npz'); i0=int(np.argmin(abs(z['beta']))); j0=int(np.argmin(abs(z['alpha'])))
    for seed,name in [(2,'Healthy'),(3,'Degraded')]:
        t,q=z[f's{seed}_task'],z[f's{seed}_q']
        ti,tj=np.unravel_index(np.argmin(t),t.shape)
        assert abs(z['alpha'][tj])<=0.2+1e-9 and abs(z['beta'][ti])<=0.2+1e-9 and t[i0,j0]-t.min()<0.035
        m['SliceQRatio'+name]=f"{q[i0,j0]/q.min():.0f}"
    return m

CELLS={}

def baseline_table():
    """Appendix table of every Sudoku-Extreme batch under one test protocol; fills CELLS for the main table."""
    per=pd.DataFrame(json.loads((DATA/'baselines/per_seed_recomputed.json').read_text(encoding='utf-8')))
    new,old,_,_=load(); pool=pd.read_csv(DATA/'derived/fromscratch_pool_scaling.csv')
    def ms(x): return f"{np.mean(x):.2f} $\\pm$ {np.std(x,ddof=1):.2f}"
    trm_ids=per[(per.model=='TRM')&(per.K_eval==1)].set_index('seed').test_ids_sha256
    rows=[]; checks={}
    def old_model(name,label,training):
        d={k:per[(per.model==name)&(per.K_eval==k)].sort_values('seed') for k in (1,8,32)}
        assert all(len(v)==5 for v in d.values()) and (d[1].test_ids_sha256.values==trm_ids.values).all()
        rows.append(f"{label} & {training} & 5 & {ms(d[1].first_percent)} & {ms(d[8].q_percent)} & {ms(d[32].q_percent)} & {ms(d[32].any_percent)}"+r' \\')
        checks[name]=d[8].q_percent.mean()
    t=per[(per.model=='TRM')&(per.K_eval==1)]; assert len(t)==5
    legacy=(PAPER/'sections/legacy_numbers.tex').read_text(encoding='utf-8')
    assert '\\newcommand{\\oldTRMFirstKOne}{'+f"{t.first_percent.mean():.2f}"+'}' in legacy, 'TRM row must equal the quoted macro'
    rows.append(f"TRM (re-run) & Authors' recipe, $B{{=}}768$ & 5 & {ms(t.first_percent)} & --- & --- & ---"+r' \\')
    CELLS['TRM']=(ms(t.first_percent),'---','---','---')
    old_model('xRRM-K1','CoRe','Episodic, 1 chain, $B{=}480$')
    old_model('xRRM-K8','CoRe','Episodic, 8 chains')
    for cohort,label in [('local_reference','Refill, 8 chains (preliminary)'),('core4090_20261024','Refill, 8 chains (repeat)')]:
        d=old[(old.cohort==cohort)&(old.spec.str.strip()=='r_rf')].sort_values('seed'); assert len(d)==5
        assert (d.k1_test_ids_sha256.values==trm_ids.values).all()
        rows.append(f"CoRe & {label} & 5 & {ms(d.k1_chain0)} & {ms(d.k8_q_select)} & {ms(d.k32_q_select)} & {ms(d.k32_any)}"+r' \\')
        CELLS[cohort]=(ms(d.k1_chain0),ms(d.k8_q_select),ms(d.k32_q_select),ms(d.k32_any))
        checks[cohort]=d.k8_q_select.mean()
    w=pool[pool.rule=='winner']; d=new[new.arm=='r_rf'].sort_values('seed'); assert len(d)==3
    assert (d.k1_ids_sha256.values==trm_ids.values[:3]).all()
    # The three refill rows are one configuration: identical specification digests.
    digests=set(d.spec_digest)|set(old[old.spec.str.strip()=='r_rf'].query("cohort in ['local_reference','core4090_20261024']").spec_digest)
    assert len(digests)==1, digests
    rows.append(f"CoRe & Refill, 8 chains (competition) & 3 & {ms(d.k1_chain0)} & {ms(d.k8_q_select)} & {ms(w[w.K==32].q_select)} & {ms(w[w.K==32]['any'])}"+r' \\')
    checks['scratch']=d.k8_q_select.mean()
    f=old[(old.cohort=='v6_M1a')&(old.spec.str.strip()=='ft_rf_e0')].sort_values('seed'); assert len(f)==5
    rows.append(f"CoRe & Episodic, then refill fine-tuning & 5 & {ms(f.k1_chain0)} & {ms(f.k8_q_select)} & {ms(f.k32_q_select)} & {ms(f.k32_any)}"+r' \\')
    checks['finetune']=f.k8_q_select.mean()
    assert min(v for k,v in checks.items() if k!='xRRM-K1')>91, checks
    return rows

def all_runs_table():
    """Appendix: every batch behind the main-table rows, one row per batch."""
    rows=baseline_table()
    head=(r'Model & Training & Runs & $K=1$ & \multicolumn{2}{c}{Selected from pool} & Any correct \\'
          '\n'+r'\cmidrule(lr){5-6}\cmidrule(lr){7-7}'+'\n'+r' & & & & $K=8$ & $K=32$ & $K=32$')
    caption=(r'\textbf{All Sudoku-Extreme runs under the test protocol of Table~\ref{tab:main} (\%).} Mean $\pm$ sample SD over runs. '
             r'All CoRe rows train with winner replay; from-scratch runs train for $65{,}104$ updates, and fine-tuning adds $8{,}192$ refill updates without halt exploration to the episodic 8-chain runs. '
             r'The three refill batches share one configuration and are not pooled; the repeat batch is the CoRe row of Table~\ref{tab:main}.')
    return '\n'.join([r'\begin{table*}[t]',r'\centering',r'\small',r'\setlength{\tabcolsep}{3.5pt}',r'\caption{'+caption+'}',r'\label{tab:all-runs}',
                      r'\begin{tabular}{llcrrrr}',r'\toprule',head+r' \\',r'\midrule',*rows,r'\bottomrule',r'\end{tabular}',r'\end{table*}',''])

def cell(x, best=False):
    """Mean with a small grey SD; one value prints without SD."""
    x = np.asarray(x, float); m = f"{x.mean():.2f}"
    if best: m = r'\textbf{' + m + '}'
    if len(x) < 2: return m
    return m + r'{\,\scriptsize\color{black!55}$\pm$' + f"{x.std(ddof=1):.2f}" + '}'

def main_table():
    """Multi-task main table: our runs only, one row per model, tasks as column groups."""
    assert CELLS, 'all_runs_table() must run first'
    per = pd.DataFrame(json.loads((DATA/'baselines/per_seed_recomputed.json').read_text(encoding='utf-8')))
    _, old, _, game = load(); old['spec'] = old.spec.str.strip(); game['spec'] = game.spec.str.strip()
    trm_s = per[(per.model=='TRM')&(per.K_eval==1)].sort_values('seed').first_percent.to_numpy()
    rep = old[(old.cohort=='core4090_20261024')&(old.spec=='r_rf')].sort_values('seed')
    maze = old[(old.cohort=='v5_M4')&(old.spec=='mz_r8')].sort_values('seed')
    maze_trm = old[(old.cohort=='v5_M4')&(old.spec=='mz_trm')].sort_values('seed').k1_chain0.to_numpy()
    g = game[game.spec=='g16_compact']; g1 = g[g.K==1].sort_values('seed'); g8 = g[g.K==8].sort_values('seed')
    g_trm = game[(game.spec=='trm_g24')&(game.K==1)].strict_first.to_numpy()
    assert len(trm_s)==5 and len(rep)==5 and len(maze)==3 and len(maze_trm)==3 and len(g1)==len(g8)==4 and len(g_trm)==1
    core = dict(s1=rep.k1_chain0, s8=rep.k8_q_select, m1=maze.k1_chain0, m8=maze.k8_q_select, g1=g1.strict_first, g8=g8.Verifier_at_K)
    base = dict(s1=trm_s, m1=maze_trm, g1=g_trm)
    reported = json.loads((DATA/'baselines/reported_values.json').read_text(encoding='utf-8'))
    legacy = (PAPER/'sections/legacy_numbers.tex').read_text(encoding='utf-8')
    for model, macro in reported['macro_checks'].items():
        v = next(r for r in reported['rows'] if r['model'] == model)['sudoku_single']
        assert '\\newcommand{\\' + macro + '}{' + f"{v:.1f}" + '}' in legacy, (model, macro)
    cols = ['s1', 's8', 'm1', 'm8', 'g1', 'g8']
    def mean_of(v): return float(np.mean(v))
    cited = [(r['model'] + r'$^\dagger$~\citep{' + r['cite'] + '}', [r['sudoku_single'], None, r['maze_single'], None, None, None]) for r in reported['rows']]
    trm = [base['s1'], None, base['m1'], None, base['g1'], None]
    ours_vals = [core[c] for c in cols]
    # Bold marks the largest mean in each column over every row shown, cited rows included.
    best = [max(mean_of(v[i]) for v in [x[1] for x in cited] + [trm, ours_vals] if v[i] is not None) for i in range(6)]
    def fmt(v, i, published):
        if v is None: return '---'
        bold = bool(np.isclose(mean_of(v), best[i]))
        if published: return r'\textbf{' + f"{v:.1f}" + '}' if bold else f"{v:.1f}"
        return cell(v, bold)
    rows = [name + ' & ' + ' & '.join(fmt(v, i, True) for i, v in enumerate(vals)) + r' \\' for name, vals in cited]
    rows.append(r'\midrule')
    rows.append('TRM (our run) & ' + ' & '.join(fmt(v, i, False) for i, v in enumerate(trm)) + r' \\')
    rows.append(r'\rowcolor{CoReRow}' + '\n' + r'CoRe (ours) & ' + ' & '.join(fmt(v, i, False) for i, v in enumerate(ours_vals)) + r' \\')
    head = (r' & \multicolumn{2}{c}{Sudoku-Extreme ($\uparrow$)} & \multicolumn{2}{c}{Maze-Unique ($\uparrow$)} & \multicolumn{2}{c}{Game-of-24 ($\uparrow$)} \\' '\n'
            r'\cmidrule(lr){2-3}\cmidrule(lr){4-5}\cmidrule(lr){6-7}' '\n'
            r'Model & Single & Q@8 & Single & Q@8 & Single & Ver.@8')
    caption = (r'\textbf{Test accuracy on three reasoning tasks (\%, $\uparrow$).} Mean $\pm$ sample SD over runs. '
               r'Single reads one chain ($K=1$); Q@8 selects among eight chains by the learned correctness score on Sudoku-Extreme and Maze-Unique, '
               r'whereas Ver.@8 uses a label-free symbolic verifier on Game-of-24. '
               r'$^\dagger$Published single-trajectory results under authors\textquotesingle\ protocols (HRM/URM Maze-Unique from \citealp{huang2026eqr}); '
               r'bottom rows are our runs (Appendix~\ref{app:baselines}; CoRe Sudoku reports the five-run repeat batch, Table~\ref{tab:all-runs} lists all refill batches).')
    return '\n'.join([r'\begin{table*}[t]', r'\centering', r'\small', r'\definecolor{CoReRow}{HTML}{EAF2F8}',
                      r'\setlength{\tabcolsep}{5.5pt}', r'\renewcommand{\arraystretch}{1.15}', r'\caption{' + caption + '}', r'\label{tab:main}',
                      r'\begin{tabular}{lrrrrrr}', r'\toprule', head + r' \\', r'\midrule', *rows, r'\bottomrule', r'\end{tabular}', r'\end{table*}', ''])

def factor_table(old,contrasts):
    """Appendix table of observed differences between training configurations of matched preliminary runs (existing data).

    The configurations differ in more than the named factor: batch sizes (run_meta.json of each run: ft_* and r_rf use 132 rows,
    r1_rf uses 480) and, for the fine-tuning pairs, the training GPU type of some seeds. Both are shown, not hidden."""
    plan=[('With vs.\\ without halt exploration ($\\varepsilon=0.1$ vs.\\ $0$)','ft_rf','ft_rf_e0','Fine-tuning, refill','132 / 132'),
          ('With vs.\\ without anchor replay of chain 0','ft_rf_anchor','ft_rf','Fine-tuning, refill','132 / 132'),
          ('Eight-chain vs.\\ one-chain training','r_rf','r1_rf','From scratch, refill','132 / 480')]
    rows=[]; note={}
    for name,a,b,setting,rowsize in plan:
        m=select(old,'local_reference',a).merge(select(old,'local_reference',b),on='seed',suffixes=('_a','_b'),validate='one_to_one')
        assert len(m)==5
        diff_gpu=int((m.train_gpu_a!=m.train_gpu_b).sum()); note[a]=diff_gpu
        cells=[]
        for c in ['k1_chain0','k8_q_select']:
            s=summary(m[c+'_a']-m[c+'_b']); cells.append(f"{s['mean']:+.2f} $\\pm$ {s['sd']:.2f}")
            if c=='k1_chain0':
                ref={'ft_rf':'epsilon_descriptive','ft_rf_anchor':'anchor_descriptive'}.get(a)
                if ref:  # contrasts.csv stores ft_rf minus the other arm for both rows
                    d=contrasts[contrasts.contrast==ref].sort_values('seed').delta_pp.to_numpy()
                    d=d if a=='ft_rf' else -d
                    assert np.allclose(d,(m[c+'_a']-m[c+'_b']).to_numpy(),atol=1e-8),ref
        rows.append(f'{name} & {setting} & {rowsize} & {diff_gpu}/{len(m)} & '+' & '.join(cells)+r' \\')
    assert (note['ft_rf'],note['ft_rf_anchor'],note['r_rf'])==(4,3,0),note
    return table("Observed differences between training configurations of matched preliminary runs, first minus second, in points (mean $\\pm$ sample SD over five seeds, paired by seed; independent $K=1$ accuracy and Q-selected accuracy at $K=8$, $2{,}048$ test puzzles per run). The configurations differ in more than the named component: the column ``Rows'' gives the training batch sizes of the two configurations, ``Env.'' counts the seeds whose two runs were trained in different computing environments, and the sampled noise is not paired between the two runs of a seed. The anchor adds the same-noise replay of chain~0 whenever it is not the winner. The eight-chain/one-chain row includes the degraded run (seed~3). These differences are descriptive and were not prespecified as a family; the SD of the anchor row is dominated by seed~1, whose reference run (with $\\varepsilon=0.1$, no anchor) reaches only $65.77\\%$.",'tab:factor-contrasts','Comparison & Setting & Rows & Env. & $\\Delta$ $K=1$ & $\\Delta$ Q@8',rows,'lllcrr')

def tau_paired(stem):
    """Chain-0 correctness at step 16, tau=0 minus tau=1, paired on the same 1,024 puzzles of one checkpoint."""
    z=np.load(DATA/'mechanism/seed3_dwell_tau_20261017.npz')
    o1=z[f'{stem}_tau1_ok'][15,:,0]; o0=z[f'{stem}_tau0_ok'][15,:,0]; assert o1.shape==o0.shape==(1024,)
    d=o0.astype(float)-o1.astype(float)
    return dict(gain=int((o0&~o1).sum()),loss=int((~o0&o1).sum()),net=100*float(d.mean()),se=100*float(d.std(ddof=1)/np.sqrt(len(d))))

def tau_table():
    """Appendix table: inference noise scale on the healthy (seed 2) and degraded (seed 3) preliminary runs."""
    j=json.loads((DATA/'mechanism/seed3_dwell_tau_20261017.json').read_text(encoding='utf-8'))
    assert j['K']==8 and j['puzzles']==1024 and j['weights']=='ema' and j['T']==32
    rows=[]
    for stem,name in [('s2_final','Seed 2 (healthy)'),('s3_final','Seed 3 (degraded)')]:
        for tau,tag in [(1.0,'tau1'),(0.5,'tau0.5'),(0.0,'tau0')]:
            m=j['models'][f'{stem}_{tag}']
            assert m['tau']==tau and m['spec']=='r_rf' and m['checkpoint_updates']==65104
            r=m['rates_steps_8_16']; assert abs(r['escape']-r['cw']/(r['cc']+r['cw']))<1e-9
            t=m['T16']
            rows.append((name if tau==1.0 else '')+f" & {tau:g} & {100*t['single']:.2f} & {100*t['p_mean']:.2f} & {100*t['q']:.2f} & {100*t['any']:.2f} & {100*r['escape']:.2f}"+r' \\')
    return table('Inference noise scale $\\tau$ on two preliminary from-scratch runs (final EMA weights, $1{,}024$ validation puzzles, eight chains, $16$ steps; one checkpoint each; scales are compared on the same puzzles, with paired differences in the text). The scale multiplies the sampled $\\xi$ in Eq.~\\eqref{eq:noise}, and $\\tau=0$ removes the perturbation. Chain~0 and per-chain accuracy read step $16$; Q@8 selects by correctness score and Any@8 uses labels. Escape is the share of correct chain-steps followed by a wrong step, over steps $8$--$16$.','tab:noise-scale','Run & $\\tau$ & Chain 0 & Per chain & Q@8 & Any@8 & Escape',rows,'lcrrrrr')

def fixed_step_table():
    """Appendix table: is commit-x2 only an early read? Chain-0 accuracy at fixed steps vs. commit-x2 (validation, preliminary runs)."""
    z=np.load(DATA/'mechanism/seed3_dwell_20261017.npz'); saved=json.loads((DATA/'mechanism/commit_readout_20261020.json').read_text(encoding='utf-8'))['models']
    rows=[]
    for name,label in [('s0','Seed 0'),('s1','Seed 1'),('s2','Seed 2'),('s4','Seed 4'),('s3','Seed 3 (degraded)')]:
        ok=z[f'{name}_final_ok']; q=z[f'{name}_final_q'].astype(np.float64); assert ok.shape==(32,2048,8)
        c0=100*ok[:16,:,0].mean(1)                      # chain-0 accuracy if every chain is read at step t
        h=q>0; cond=np.zeros_like(h); cond[1:]=h[:-1]&h[1:]
        first=np.where(cond[:16].any(0),cond[:16].argmax(0),15)
        okc=np.take_along_axis(ok[:16],first[None],0)[0]; x2=100*okc[:,0].mean(); mean_step=float(first.mean()+1)
        s=saved[name]['T16']; assert abs(x2-100*s['x2']['chain0'])<1e-9 and abs(c0[15]-100*s['fixed']['chain0'])<1e-9 and abs(mean_step-s['x2']['mean_steps'])<1e-9,name
        best=int(np.argmax(c0)); near=int(round(mean_step))-1
        rows.append(f'{label} & {c0[15]:.2f} & {c0[best]:.2f} ({best+1}) & {c0[near]:.2f} ({near+1}) & {x2:.2f} & {mean_step:.2f}'+r' \\')
    return table('Is commit-x2 only an early read? Chain-0 accuracy ($\\%$) of the five preliminary runs on $2{,}048$ validation puzzles with eight chains, final EMA weights: every chain read at step $16$; at the best single step (in parentheses) chosen among steps $1$--$16$ on the same puzzles; at the step nearest the mean commit-x2 read step; and by commit-x2, which reads each chain at its own step. The best-step column is selected on the evaluated puzzles and is therefore optimistic. Commit-x2 was chosen after seeing seed~3 (post hoc), and these are validation values, not test results.','tab:fixed-step','Run & Step 16 & Best step & Near mean read & Commit-x2 & Mean read step',rows,'lrrrrr')

def render(out):
    macros={}
    for key,s in out['arms'].items():
        for suffix,field in [('Mean','mean'),('SD','sd'),('N','n')]:
            if s[field] is not None:macros[key+suffix]=str(s[field]) if field=='n' else f'{s[field]:.2f}'
    for key,s in out['contrasts'].items():
        macros[key+'Delta']=f"{s['mean']:.2f}"
        if s['sd'] is not None:
            macros[key+'DeltaSD']=f"{s['sd']:.2f}"
            if not key.startswith('MOne'):macros[key+'SD']=f"{s['sd']:.2f}"
        if 'n' in s:macros[key+'N']=str(s['n'])
    for key,s in out['maze'].items():
        macros['Maze'+key+'Mean']=f"{s['mean']:.2f}";macros['Maze'+key+'SD']=f"{s['sd']:.2f}"
    for key,s in [('MazeRefill',out['maze']['RefillK1Chain0']),('MazeTrm',out['maze']['TrmK1Chain0'])]:
        macros[key+'Mean']=f"{s['mean']:.2f}";macros[key+'SD']=f"{s['sd']:.2f}"
    for word,k in [('One',1),('Eight',8),('ThirtyTwo',32)]:
        for tag,metric in [('Verifier','Verifier_at_K'),('First','strict_first')]:
            s=out['game24'][f'g16_compact:K{k}'][metric]
            macros['GameCompact'+tag+word]=f"{s['mean']:.2f}";macros['GameCompact'+tag+word+'SD']=f"{s['sd']:.2f}"
    macros.update(derived_macros())
    target=PAPER/'sections';target.mkdir(exist_ok=True)
    macros={tex_name(k):v for k,v in macros.items()}
    assert all(k.isalpha() for k in macros) and len(macros)==len(set(macros)),'macro names must be unique letters'
    (target/'result_numbers.tex').write_text('% Generated by scripts/build_numbers.py; accuracy %, effects pp.\n'+'\n'.join('\\newcommand{\\'+k+'}{'+v+'}' for k,v in macros.items())+'\n',encoding='utf-8')
    rows=[]
    for cohort,prefix,n in [('Fine-tuning','MOneA',5),('From scratch','MOneB',3)]:
        for method,key in [('Winner replay','Wta'),('Random chain','Random'),('Mean loss','Mean')]:rows.append(f'{cohort} & {method} & {n} & {pm(out["arms"][prefix+key])}'+r' \\')
    main=table('Training-rule competition on Sudoku-Extreme: single-chain test accuracy ($K=1$, \\%). Mean $\\pm$ sample SD over runs. Fine-tuning continues five matched parent checkpoints; from-scratch training uses three independent runs per rule. The two experiments are not pooled.','tab:competition','Experiment & Training rule & $n$ & Accuracy',rows,'llcr')
    rows=[]
    for key,name in [('EOne','Batching: refill vs.\\ episodic'),('ESix','Loss reweighting by $n_t/B$'),('ETwoCollapse','Continuation, 1-chain training'),('ETwoKEight','Continuation, 8-chain training')]:
        s=out['contrasts'][key];rows.append(f'{name} & {s["n"]} & {pm(s)}'+r' \\')
    control=table('Sudoku occupancy controls (points; mean $\\pm$ sample SD). Batching and loss reweighting continue five matched parents and compare independent $K=1$ test accuracy; reweighting multiplies the task and correctness losses by $n_t/B$. For 1-chain training the continuation row reports final minus best validation accuracy, with the prespecified criterion that each run stays above $-5$; for 8-chain training it reports test accuracy minus that of the uncontinued run, with the criterion that each run stays above $-1$. Both criteria fail. Baselines and treatments differ in implementation and computing environment, and exposure is not matched.','tab:mechanism-controls','Control & $n$ & Effect (points)',rows,'lcr')
    rows=[]
    rule_names={'r_rf':'Winner replay','r_rf_rand':'Random chain','r_rf_mean_ck':'Mean loss'}
    for rid,s in out['readout'].items():rows.append(f'{rule_names[s["arm"]]} & {s["seed"]} & {s["fixed"]:.2f} & {s["x2"]:.2f} & {s["delta"]:+.2f} & {s["mean_steps"]:.2f}'+r' \\')
    readout=table('Commitment readout of the from-scratch runs: chain-0 test accuracy (\\%) read at step $16$ (fixed) or by commit-x2, the difference in points, and the mean read step. Both readings come from one evaluation pass; the primary $K=1$ and $K=8$ results come from other passes and are never subtracted from these values.','tab:readout-scratch','Rule & Run & Fixed & Commit-x2 & $\\Delta$ & Read step',rows,'lcrrrr')
    (target/'result_tables.tex').write_text('% Generated table commands; input once, invoke where required.\n'+r'\newcommand{\AllRunsTable}{'+'\n'+all_runs_table()+'}\n'+r'\newcommand{\MainBaselineTable}{'+'\n'+main_table()+'}\n'+r'\newcommand{\CompetitionTable}{'+'\n'+main+'}\n'+r'\newcommand{\MechanismControlsTable}{'+'\n'+control+'}\n'+r'\newcommand{\ReadoutScratchTable}{'+'\n'+readout+'}\n',encoding='utf-8')
    app=''
    _,old,contrasts,game=load(); rows=[]
    for spec,model in [('mz_trm','TRM'),('mz_r8','CoRe')]:
        for _,r in select(old,'v5_M4',spec).iterrows():
            vals=['---' if pd.isna(r[c]) else f'{r[c]:.2f}' for c in ['k1_chain0','k8_chain0','k8_q_select','k8_any']]
            rows.append(model+f' & {int(r.seed)} & '+' & '.join(vals)+r' \\')
    app+=table('Maze-Unique test accuracy (\\%), three runs per model and $1{,}000$ test mazes per run. TRM is deterministic and is evaluated with one chain. Q-selected accuracy and label-based any-correct coverage are distinct metrics.','tab:maze-runs','Model & Run & $K=1$ & \\multicolumn{3}{c}{$K=8$ pool} \\\\\n\\cmidrule(lr){4-6}\n & & & Chain 0 & Q-selected & Any correct',rows,'lcrrrr')
    rows=[]
    game_names={'g16_compact':'Episodic, 16 chains','g16_refill':'Refill, 16 chains','g8_compact':'Episodic, 8 chains','g8_refill':'Refill, 8 chains','g1_compact':'Episodic, 1 chain','g1_refill':'Refill, 1 chain','trm_g24':'TRM'}
    order={s:i for i,s in enumerate(game_names)}
    for (spec,k),d in sorted(game.groupby(['spec','K']),key=lambda item:(order[item[0][0].strip()],item[0][1])):
        rows.append(game_names[spec.strip()]+f' & {k} & {len(d)} & {pm(summary(d.strict_first))} & {pm(summary(d.Verifier_at_K))}'+r' \\')
    app+=table('Game-of-24 test accuracy (\\%). Each run is tested on $409$ puzzles at a checkpoint chosen on $95$ validation puzzles. First-candidate accuracy and label-free verifier selection are separate metrics. Episodic training with $16$ chains has four runs; every other configuration has one run and no SD.','tab:game24','Training & Chains $K$ & Runs & First candidate & Verifier-selected',rows,'lccrr')
    rows=[]
    new,old,_,_=load()
    exposure_rows=[('Batching control','local_reference','ft_b0','Episodic'),('Batching control','local_reference','ft_rf_e0','Refill'),
                   ('From scratch, refill','local_reference','r1_rf','1 chain'),('From scratch, refill','local_reference','r_rf','8 chains (preliminary runs)'),
                   ('Loss reweighting','lab3090_e2e6_20261024','ft_b0_cb','Episodic, $n_t/B$ weights'),('Longer episodic','lab3090_e2e6_20261024','ft_b0_x4','Episodic, $4\\times$ updates'),
                   ('Continuation','lab3090_e2e6_20261024','r1_rf_cont','1-chain training'),('Continuation','core4090_20261024','r_rf_cont','8-chain training'),
                   ('Fine-tuning competition','v6_M1a','ft_rf_e0','Winner replay'),('Fine-tuning competition','v6_M1a','ft_rf_e0_rand','Random chain'),('Fine-tuning competition','v6_M1a','ft_rf_e0_mean_ck','Mean loss')]
    for group,cohort,spec,name in exposure_rows:
        d=select(old,cohort,spec);s=summary(d.fresh_examples/1e6)
        rows.append(f'{group} & {name} & {len(d)} & {pm(s)}'+r' \\')
    for arm,name in [('r_rf','Winner replay'),('r_rf_rand','Random chain'),('r_rf_mean_ck','Mean loss')]:
        d=new[new.arm==arm]
        rows.append(f'From-scratch competition & {name} & {len(d)} & {pm(summary(d.fresh_examples/1e6))}'+r' \\')
    app+=table('Fresh training examples seen by each configuration (millions, counting repeated presentations). Equal update counts do not imply equal exposure. Continuation rows count only examples seen after continuation began.','tab:exposure','Experiment & Configuration & Runs & Fresh examples ($10^6$)',rows,'llcr')
    old['spec']=old.spec.str.strip(); contrasts['contrast']=contrasts.contrast.str.strip()
    app+=factor_table(old,contrasts)+tau_table()+fixed_step_table()
    (target/'appendix_tables.tex').write_text('% Generated table command; input once, invoke where required.\n'+r'\newcommand{\EmpiricalAppendixTables}{'+'\n'+app+'}\n',encoding='utf-8')
    evidence=PAPER/'evidence';evidence.mkdir(exist_ok=True)
    interface=['# Generated data interface','','Input `sections/result_numbers.tex` once before prose. All numbers are generated from `data/source_manifest.json`; percent-valued accuracy macros contain no percent sign. Effects are pp. SD is sample SD over seeds.','','## Main macros','']
    interface += [f'- `\\{k}` = `{v}`' for k,v in macros.items()]
    interface += ['','## Tables','','Input each file once; definitions do not emit tables.','- `sections/result_tables.tex`: `\\CompetitionTable` (`tab:competition`), `\\MechanismControlsTable` (`tab:mechanism-controls`), `\\ReadoutMOneBTable` (`tab:readout-m1b`).','- `sections/appendix_tables.tex`: `\\EmpiricalAppendixTables` emits `tab:maze-seeds`, `tab:game24`, `tab:exposure`.','','M1a seed IDs pair parent checkpoints; M1b runs are independent even when seed IDs match. M1b has three seeds in every arm, gate inconclusive, strict protocol false. Game24 g16_compact has four seeds, other arms one. x2 minus fixed is computed only within each readout.']
    (evidence/'data_interface.md').write_text('\n'.join(interface)+'\n',encoding='utf-8')
    return macros

if __name__=='__main__':
    verify()
    out=derive();macros=render(out)
    print(f'Generated {len(macros)} macros; main + appendix tables; {len(INPUTS)} frozen inputs.')
