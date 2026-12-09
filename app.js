// ---------- Firebase : connexion par e-mail, données en temps réel ----------
import {initializeApp} from 'https://www.gstatic.com/firebasejs/10.12.2/firebase-app.js';
import {getAuth,signInWithCustomToken,sendSignInLinkToEmail,isSignInWithEmailLink,signInWithEmailLink,onAuthStateChanged,signOut,browserLocalPersistence,setPersistence} from 'https://www.gstatic.com/firebasejs/10.12.2/firebase-auth.js';
import {getFirestore,doc,collection,onSnapshot,setDoc,deleteDoc,getDoc} from 'https://www.gstatic.com/firebasejs/10.12.2/firebase-firestore.js';
import {firebaseConfig,MANAGERS} from './firebase-config.js';
import {SEED} from './seed.js';



// ===== GEN-START (règles de rotation, partagées avec le script de génération) =====
const LEAVE = ['V','W','WO','F','MAL','FORM','RECUP','O','CM','D','DP'];
const WORK = ['TOT','ADM','MT','PERM'];
// 8 lignes de rotation (lun→dim). Chaque personne descend d'une ligne par semaine.
const LINES = [
  ['PERM','PERM','PERM','PERM','MT','R','R'],    // Semaine de nuits : PERM lun-jeu, MT vendredi
  ['W','W','W','W','W','R','R'],
  ['TOT','TOT','TOT','R','ADM','ADM','ADM'],     // WE ADM : TOT lun-mer, repos jeudi, ADM ven-dim
  ['TOT','R','R','MT','MT','R','R'],             // Après WE ADM : TOT lundi, repos mar-mer, MT jeu-ven
  ['W','W','W','W','W','R','R'],
  ['W','W','W','W','W','R','R'],
  ['MT','MT','MT','R','PERM','PERM','PERM'],     // WE PERM : MT lun-mer, repos jeudi, PERM ven-dim
  ['R','R','MT','ADM','ADM','R','R']             // Après WE PERM : repos lun-mar, MT mer, ADM jeu-ven
];
// Un week-end toutes les 4 semaines pour chacun (WE ADM en semaine 3, WE PERM en semaine 7).
const LINE_NAMES = ['Semaine de nuits','Semaine normale','Week-end ADM','Retour WE ADM','Semaine normale','Semaine normale','Week-end PERM','Retour WE PERM'];
// Ordre des débuts de shift : on évite de passer à un shift plus tôt que la veille.
const RANK = {TOT:0,ADM:1,MT:2,PERM:3};
function dParse(s){const [y,m,d]=s.split('-').map(Number);return Date.UTC(y,m-1,d)}
function dFmt(t){const d=new Date(t);return d.getUTCFullYear()+'-'+String(d.getUTCMonth()+1).padStart(2,'0')+'-'+String(d.getUTCDate()).padStart(2,'0')}
function dAdd(s,n){return dFmt(dParse(s)+n*864e5)}
function dow(s){return (new Date(dParse(s)).getUTCDay()+6)%7} // 0 = lundi
function mondayOf(s){return dAdd(s,-dow(s))}
function daysBetween(a,b){const out=[];for(let t=dParse(a);t<=dParse(b);t+=864e5)out.push(dFmt(t));return out}
function weekIndex(start,s){return Math.floor((dParse(mondayOf(s))-dParse(mondayOf(start)))/(7*864e5))}
// Cycle de rotation adapté à la taille de l'équipe : une semaine de nuits, un WE ADM (+ retour),
// un WE PERM (+ retour), et des semaines normales entre les deux, réparties pour espacer les week-ends.
// Avec 8 personnes on retrouve exactement le cycle de 8 semaines ci-dessus.
function rotLayout(n){
  n=Math.max(6,n||8);const k=n-2-Math.round(n/2);
  const L=[],names=[];for(let i=0;i<n;i++){L.push(LINES[1]);names.push('Semaine normale')}
  const put=(i,ln,nm)=>{L[i]=LINES[ln];names[i]=nm};
  put(0,0,'Semaine de nuits');put(k,2,'Week-end ADM');put(k+1,3,'Retour WE ADM');put(n-2,6,'Week-end PERM');put(n-1,7,'Retour WE PERM');
  const normals=[];for(let i=0;i<n;i++)if(names[i]==='Semaine normale')normals.push(i);
  return {n,L,names,weA:k,weP:n-2,normals};
}
function layoutOf(cfg){return rotLayout(cfg.rotN||LINES.length)}
function rotBase(cfg){return cfg.rotStart||cfg.start}
function lineOf(cfg,p,s){const n=layoutOf(cfg).n;return (((p.pos||0)+weekIndex(rotBase(cfg),s))%n+n)%n}
function baseCode(cfg,p,s){if(p.fixed)return dow(s)<5?'W':'R';return layoutOf(cfg).L[lineOf(cfg,p,s)][dow(s)]}
function rawCode(v){return v?String(v).replace('*',''):''}
function isLocked(v){return !!v&&(String(v).endsWith('*')||LEAVE.includes(rawCode(v)))}
function hashStr(s){let h=2166136261;for(const c of s){h^=c.charCodeAt(0);h=Math.imul(h,16777619)}return h>>>0}
// Génère le planning à partir de `from` en gardant congés et cellules modifiées à la main.
// Prépare la ligne de rotation de chacun, semaine par semaine. Si une personne doit faire
// les nuits ou un week-end alors qu'elle est absente cette semaine-là, ou que des vacances / wish
// commencent la semaine suivante, elle échange sa place avec quelqu'un en semaine normale
// (celui dont le dernier week-end est le plus ancien).
function planLines(cfg,cells,from){
  const pos={};const rot=cfg.people.filter(p=>!p.fixed);rot.forEach(p=>pos[p.id]=p.pos||0);
  const map={};const lastWE={},lastT={};
  const isLeave=(pid,d)=>{const c=rawCode((cells[pid]||{})[d]);return LEAVE.includes(c)&&c!=='F'};
  for(const d of daysBetween(cfg.start,dAdd(from,-1)))if(dow(d)===5)rot.forEach(p=>{const c=rawCode((cells[p.id]||{})[d]);if(c==='ADM'||c==='PERM'){lastWE[p.id]=d;lastT[p.id]=c[0]}});
  const lay=layoutOf(cfg),N=lay.n,base=rotBase(cfg);
  let w=mondayOf(base);
  while(w<=cfg.end){
    const wi=weekIndex(base,w);const L=pid=>((pos[pid]+wi)%N+N)%N;
    if(w>=mondayOf(from)){
      const wk=daysBetween(w,dAdd(w,6)),nx=daysBetween(dAdd(w,7),dAdd(w,11));
      const isWE=ln=>ln===lay.weA||ln===lay.weP;
      const busy=(pid,ln)=>wk.some(d=>isLeave(pid,d))||(isWE(ln)&&nx.some(d=>isLeave(pid,d)));
      const here=x=>!x.from||x.from<=w;
      // Week-ends alternés : après un WE PERM vient un WE ADM, et inversement.
      const tOf=ln=>ln===lay.weA?'A':ln===lay.weP?'P':'';
      const nextT=ln=>{for(let k=1;k<=N;k++){const t=tOf((ln+k)%N);if(t)return t}return ''};
      for(const ln of [0,lay.weA,lay.weP]){
        const p=rot.find(x=>L(x.id)===ln);if(!p||!busy(p.id,ln))continue;
        const sat=dAdd(w,5);const near=x=>isWE(ln)&&lastWE[x.id]&&(dParse(sat)-dParse(lastWE[x.id]))/864e5<21;
        const score=x=>(near(x)?4:0)+(tOf(ln)&&lastT[x.id]===tOf(ln)?2:0)+(lastT[p.id]&&nextT(L(x.id))===lastT[p.id]?1:0);
        const c=rot.filter(x=>lay.normals.includes(L(x.id))&&here(x)&&!busy(x.id,ln)).sort((a,b)=>(score(a)-score(b))||(lastWE[a.id]||'').localeCompare(lastWE[b.id]||''))[0];
        if(c){const t=pos[p.id];pos[p.id]=pos[c.id];pos[c.id]=t}
      }
      rot.forEach(p=>{if(isWE(L(p.id))){lastWE[p.id]=dAdd(w,5);lastT[p.id]=L(p.id)===lay.weA?'A':'P'}});
    }
    map[w]={};rot.forEach(p=>map[w][p.id]=L(p.id));w=dAdd(w,7);
  }
  return (pid,d)=>{const m=map[mondayOf(d)];return m&&m[pid]!==undefined?m[pid]:0};
}
function generate(cfg,cellsIn,from){
  const cells=JSON.parse(JSON.stringify(cellsIn||{}));
  if(cfg.locked&&from<=cfg.locked)from=dAdd(cfg.locked,1); // période importée : jamais recalculée
  const people=cfg.people;
  const days=daysBetween(cfg.start,cfg.end);
  const lineAt=planLines(cfg,cells,from);const LL=layoutOf(cfg).L;
  const cnt={};people.forEach(p=>{cnt[p.id]={TOT:0,MT:0,ADM:0}; cells[p.id]=cells[p.id]||{}});
  if(cfg.director){cells[cfg.director.id]=cells[cfg.director.id]||{}}
  for(const d of days){
    const wd=dow(d);
    if(d<from){people.forEach(p=>{const c=rawCode(cells[p.id][d]);if(cnt[p.id][c]!==undefined)cnt[p.id][c]++});continue}
    if(cfg.director){const dc=cells[cfg.director.id];if(!isLocked(dc[d]))dc[d]=wd<5?'ADM':'R'}
    const free=[];const fixed={TOT:0,MT:0,ADM:0,PERM:0};
    for(const p of people){
      if(p.from&&d<p.from)continue; // pas encore arrivé
      const cur=cells[p.id][d];
      if(isLocked(cur)){const c=rawCode(cur);if(fixed[c]!==undefined)fixed[c]++;continue}
      const b=p.fixed?baseCode(cfg,p,d):LL[lineAt(p.id,d)][wd];
      if(b==='W'){free.push(p)}else{cells[p.id][d]=b;if(fixed[b]!==undefined)fixed[b]++}
    }
    if(wd<5){
      let needTot=(wd===0?2:1);
      const prev=dAdd(d,-1);
      const okFor=(p,k)=>{const y=rawCode(cells[p.id][prev]);return !(k==='TOT'&&(y==='ADM'||y==='MT')&&dow(d)<3)};
      if(wd===4&&free.length+fixed.TOT+fixed.ADM>=6&&free.some(p=>okFor(p,'TOT')))needTot=2; // vendredi : 2 TOT quand tout le monde est là
      needTot=Math.max(0,needTot-fixed.TOT);
      const needMt=Math.max(0,1-fixed.MT);
      const order=(k)=>free.slice().sort((a,b)=>{
        const pa=rawCode(cells[a.id][prev]),pb=rawCode(cells[b.id][prev]);
        const ra=okFor(a,k)?0:1, rb=okFor(b,k)?0:1; // pas de shift plus tôt que la veille
        const sa=pa===k?0:1, sb=pb===k?0:1;            // garder les blocs (TOT-TOT, MT-MT)
        return (ra-rb)||(sa-sb)||(cnt[a.id][k]-cnt[b.id][k])||(hashStr(a.id+d+k)-hashStr(b.id+d+k));
      });
      const taken=new Set();
      for(const p of order('TOT')){if(taken.size>=needTot)break;cells[p.id][d]='TOT';taken.add(p.id)}
      let m=0;for(const p of order('MT')){if(m>=needMt)break;if(taken.has(p.id))continue;cells[p.id][d]='MT';taken.add(p.id);m++}
      for(const p of free){if(!taken.has(p.id))cells[p.id][d]='ADM'}
    }else{for(const p of free)cells[p.id][d]='R'}
    people.forEach(p=>{const c=rawCode(cells[p.id][d]);if(cnt[p.id][c]!==undefined)cnt[p.id][c]++});
  }
  return cells;
}
// Contrôle d'un jour : effectifs et repos.
function checkDay(cfg,cells,d){
  const wd=dow(d);const n={TOT:0,ADM:0,MT:0,PERM:0};
  [...cfg.people,...(cfg.former||[])].forEach(p=>{const c=rawCode((cells[p.id]||{})[d]);if(n[c]!==undefined)n[c]++});
  const bad=[],warn=[];
  // Absents en semaine (repos, récup, congés, wish, maladie…) : 4 au maximum. Directeur et personnes pas encore arrivées non comptés.
  let abs=0;const hol=cfg.people.some(p=>rawCode((cells[p.id]||{})[d])==='F');
  cfg.people.forEach(p=>{if(p.from&&d<p.from)return;const c=rawCode((cells[p.id]||{})[d]);if(c&&!WORK.includes(c))abs++});
  if(wd<5&&!hol&&abs>4)bad.push(abs+' absents (max 4)');
  if(wd<5){
    if(n.TOT<1)bad.push('Pas de TOT');
    else if(wd===0&&n.TOT<2)warn.push('1 seul TOT lundi');
    if(n.PERM<1)bad.push('Pas de PERM');
    if(n.PERM>1)warn.push(n.PERM+' PERM');
    if(n.MT<1)warn.push('Pas de MT');
    if(n.ADM<1)warn.push('Pas d\'ADM');
  }else{
    if(n.ADM<1)bad.push('Pas d\'ADM');
    if(n.PERM<1)bad.push('Pas de PERM');
  }
  const prev=dAdd(d,-1);
  cfg.people.forEach(p=>{
    const y=rawCode((cells[p.id]||{})[prev]),t=rawCode((cells[p.id]||{})[d]);
    if(y==='PERM'&&(t==='TOT'||t==='ADM'))bad.push(p.name+' : repos après nuit');
    if(y==='PERM'&&dow(prev)===6&&WORK.includes(t))warn.push(p.name+' : travaille après WE PERM');
    if(t==='TOT'&&(y==='ADM'||y==='MT')&&dow(d)>0&&dow(d)<3)warn.push(p.name+' : '+t+' après '+y);
    if(wd===5&&(t==='ADM'||t==='PERM')){for(let k=1;k<=10;k++){const s=dAdd(d,-7*k);if(s<cfg.start)break;const c=rawCode((cells[p.id]||{})[s]);if(c==='ADM'||c==='PERM'){if(c===t)warn.push(p.name+' : 2 WE '+t+' de suite');break}}}
  });
  return {n,bad,warn};
}
// ===== GEN-END =====

const DEFAULT_SHIFTS={
  TOT:{label:'Tôt',wk:'06:30–15:30',we:'',h:9,hwe:9},
  ADM:{label:'Administratif',wk:'09:30–18:30',we:'08:00–18:00',h:9,hwe:10},
  MT:{label:'Mi-temps / milieu',wk:'10:30–19:30',we:'',h:9,hwe:9},
  PERM:{label:'Permanence + nuit',wk:'14:00–23:00 + nuit → 06:00',we:'13:00–23:00 + nuit → 06:00',h:9,hwe:10}
};
const CODES=['TOT','ADM','MT','PERM','R','V','W','WO','F','RECUP','MAL','FORM','O','CM','D','DP'];
const CODE_LABEL={R:'Repos',V:'Vacances / congé',F:'Férié chômé',MAL:'Maladie',FORM:'Formation',RECUP:'Récupération',W:'Wish (vacances non confirmées)',WO:'Wish off (repos demandé, non confirmé)',O:'Funérailles',CM:'Congé maternité',D:'Déménagement',DP:'Déplacement'};
const DAYN=['lun','mar','mer','jeu','ven','sam','dim'];
const MONTHS=['janv.','févr.','mars','avr.','mai','juin','juil.','août','sept.','oct.','nov.','déc.'];

const S={cfg:null,cells:null,canEdit:false,view:'planning',hl:'',statRange:'all',db:null,loaded:false};
try{S.hl=localStorage.getItem('hl')||''}catch(e){}
const $=s=>document.querySelector(s);
const esc=s=>String(s??'').replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
function chipText(c){c=rawCode(c);return c==='RECUP'?'R':c==='WO'?'WOFF':c}
function chipClass(c){c=rawCode(c)||'R';return ['W','WO','TOT','ADM','MT','PERM','R','V','F','RECUP','MAL','O','CM','D','DP'].includes(c)?'k-'+c:'k-X'}
function fmtDay(s){const d=new Date(dParse(s));return d.getUTCDate()+' '+MONTHS[d.getUTCMonth()]}
function toast(m){const t=$('#toast');t.textContent=m;t.hidden=false;clearTimeout(toast._t);toast._t=setTimeout(()=>t.hidden=true,2600)}
function shifts(){return Object.assign({},DEFAULT_SHIFTS,S.cfg.shifts||{})}
// Jours fériés officiels du canton de Genève (calculés automatiquement pour chaque année).
function easterOf(y){const a=y%19,b=Math.floor(y/100),c=y%100,d=Math.floor(b/4),e=b%4,f=Math.floor((b+8)/25),g=Math.floor((b-f+1)/3),h=(19*a+b-d-g+15)%30,i=Math.floor(c/4),k=c%4,l=(32+2*e+2*i-h-k)%7,m=Math.floor((a+11*h+22*l)/451);
  const mo=Math.floor((h+l-7*m+114)/31),da=((h+l-7*m+114)%31)+1;return y+'-'+String(mo).padStart(2,'0')+'-'+String(da).padStart(2,'0')}
const _gvaCache={};
function genevaHolidays(y){if(_gvaCache[y])return _gvaCache[y];const e=easterOf(y);
  let s=y+'-09-01';while(dow(s)!==6)s=dAdd(s,1); // premier dimanche de septembre
  return _gvaCache[y]=[{d:y+'-01-01',label:'Nouvel An'},{d:dAdd(e,-2),label:'Vendredi saint'},{d:dAdd(e,1),label:'Lundi de Pâques'},{d:dAdd(e,39),label:'Ascension'},{d:dAdd(e,50),label:'Lundi de Pentecôte'},
    {d:y+'-08-01',label:'Fête nationale'},{d:dAdd(s,4),label:'Jeûne genevois'},{d:y+'-12-25',label:'Noël'},{d:y+'-12-31',label:'Restauration de la République'}]}
function holiday(d){return genevaHolidays(Number(d.slice(0,4))).find(h=>h.d===d)||((S.cfg&&S.cfg.holidays)||[]).find(h=>h.d===d)}
function allRows(){const r=S.cfg.people.map(p=>({...p,dir:false}));if(S.cfg.director)r.unshift({...S.cfg.director,dir:true});return r}
function noteOf(p,d){return ((S.notes||{})[p]||{})[d]||''}

function autoCode(pid,d){const p=S.cfg.people.find(x=>x.id===pid);if(!p)return dow(d)<5?'ADM':'R';const b=baseCode(S.cfg,p,d);return b==='W'?'ADM':b}


// =====================================================================
// Nouveautés : prévisionnel, échanges, export calendrier, horodatage
// =====================================================================

// ---------- prévisionnel : S.cells / S.notes / S.cfg suivent le mode ----------
S._cells=null;S._notes=null;S._cfg=null;S.mode='';
Object.defineProperty(S,'cells',{configurable:true,get(){return S.mode==='draft'&&S.draft?S.draft.cells:S._cells},set(v){if(S.mode==='draft'&&S.draft)S.draft.cells=v;else S._cells=v}});
Object.defineProperty(S,'notes',{configurable:true,get(){return S.mode==='draft'&&S.draft?S.draft.notes:S._notes},set(v){if(S.mode==='draft'&&S.draft)S.draft.notes=v;else S._notes=v}});
Object.defineProperty(S,'cfg',{configurable:true,get(){if(S.mode==='draft'&&S.draft&&S._cfg&&S.draft.end&&S.draft.end>S._cfg.end)return {...S._cfg,end:S.draft.end};return S._cfg},set(v){S._cfg=v}});
const clone=o=>JSON.parse(JSON.stringify(o||{}));
function draftDiffs(until){
  if(!S.draft)return 0;const c=S.draft.cells||{},b=(S.draft.base||{}).cells||{};let n=0;
  for(const p in c)for(const d in c[p])if((!until||d<=until)&&rawCode(c[p][d])!==rawCode((b[p]||{})[d]))n++;
  return n;
}
// Mois du prévisionnel qui contiennent des modifications non publiées.
function draftMonths(){
  if(!S.draft||!S._cfg)return [];const end=S.draft.end&&S.draft.end>S._cfg.end?S.draft.end:S._cfg.end;
  const out=[];let m=S._cfg.start.slice(0,7);while(m<=end.slice(0,7)){out.push(m);m=nextMonth(m)}return out;
}
function isDiff(p,d){if(S.mode!=='draft'||!S.draft)return false;const b=(S.draft.base||{}).cells||{};return rawCode(((S.draft.cells||{})[p]||{})[d])!==rawCode((b[p]||{})[d])}
function saveDraft(data){
  S.draft=data;render();
  queue=queue.then(()=>S.db.doc('planning/draft').set(data)).catch(e=>{toast('Échec de l\'enregistrement du prévisionnel');console.error(e)});
  return queue;
}
function patchDraft(field,patch){
  queue=queue.then(()=>S.db.doc('planning/draft').update({[field]:patch})).catch(e=>{toast('Échec de l\'enregistrement du prévisionnel');console.error(e)});
  return queue;
}
async function startDraft(){
  const cells=clone(S._cells),notes=clone(S._notes);
  await saveDraft({cells,notes,base:{cells:clone(cells),notes:clone(notes)},end:S._cfg.end,startedAt:new Date().toISOString()});
  toast('Prévisionnel créé à partir du planning actuel');
}
async function publishDraft(until){
  S._syncing=true;try{
  const d=S.draft;if(!d)return;
  const dEnd=d.end&&d.end>S._cfg.end?d.end:S._cfg.end;if(!until||until>dEnd)until=dEnd;
  const live=clone(S._cells),notes=clone(S._notes),b=d.base||{},bc=b.cells||{},bn=b.notes||{};
  let n=0;
  for(const p in d.cells)for(const day in d.cells[p])if(day<=until&&rawCode(d.cells[p][day])!==rawCode((bc[p]||{})[day])){live[p]=live[p]||{};live[p][day]=d.cells[p][day];n++}
  for(const p in d.notes||{})for(const day in d.notes[p])if(day<=until&&(d.notes[p][day]||'')!==((bn[p]||{})[day]||'')){notes[p]=notes[p]||{};notes[p][day]=d.notes[p][day]}
  const mode=S.mode;S.mode='';
  const newEnd=until>S._cfg.end?until:S._cfg.end;
  if(newEnd>S._cfg.end)await save('config',{...S._cfg,end:newEnd});
  await save('grid',{cells:live,notes});
  S.mode=mode;
  // Le prévisionnel repart du planning publié, et garde tel quel ce qui est après la date choisie.
  const cells=clone(live),nts=clone(notes),base={cells:clone(live),notes:clone(notes)};
  const keep=(src,dst)=>{for(const p in src||{})for(const day in src[p])if(day>until){dst[p]=dst[p]||{};dst[p][day]=src[p][day]}};
  keep(d.cells,cells);keep(d.notes,nts);keep(bc,base.cells);keep(bn,base.notes);
  await saveDraft({cells,notes:nts,base,end:dEnd,startedAt:d.startedAt||new Date().toISOString(),publishedAt:new Date().toISOString(),publishedUntil:until});S.pubUntil=null;render();
  toast(n+' modification(s) publiée(s) jusqu\'au '+fmtDay(until)+' '+until.slice(0,4));
  }finally{S._syncing=false}
}
async function resetDraft(){await startDraft();toast('Prévisionnel remis à zéro')}
function draftBanner(){
  if(!S.draft)return `<section class="panel draftbox"><h3>Planning prévisionnel</h3><p>Prépare le planning à l'avance sans que l'équipe le voie. Rien ne change pour les autres tant que tu n'as pas cliqué sur « Publier ».</p><div class="bar"><button class="btn primary" id="dr-start">Commencer à partir du planning actuel</button></div></section>`;
  const n=draftDiffs();const blank=S.draft.blank||[];const ms=draftMonths().filter(m=>!blank.includes(m));
  if(!S.pubUntil||!ms.includes(S.pubUntil))S.pubUntil=ms[ms.length-1];
  const until=lastDay(S.pubUntil);const nu=draftDiffs(until);
  const list=draftReqsHtml();const todo=S._dreqTodo||0;const open=panelOpen('dreqs',false);
  const gm=S.genM&&draftMonths().includes(S.genM)?S.genM:(blank[0]||S.month);
  const todoM=draftTodoFor(gm).length;
  return `<div class="dsteps">
    <section class="dstep ${open?'open':''}"><div class="dsh"><span class="stepn">1</span><b>Demandes à rentrer</b></div>
      <p class="note">Congés, wish, off et échanges de l'équipe à mettre dans le prévisionnel.</p>
      <button type="button" class="btn small ${todo?'primary':''}" id="dr-list">${todo?todo+' à rentrer':'Tout est rentré'} ${open?'▴':'▾'}</button></section>
    <section class="dstep"><div class="dsh"><span class="stepn">2</span><b>Créer automatiquement</b></div>
      <label class="pubsel"><span>Mois</span><select id="dr-genm">${draftMonths().map(m=>`<option value="${m}" ${m===gm?'selected':''}>${monthLabel(m).toLowerCase()}${blank.includes(m)?' (vierge)':''}</option>`).join('')}</select></label>
      ${todoM?`<label class="chk"><input type="checkbox" id="dr-inc" ${S.genInc===false?'':'checked'}> Ajouter d'abord les ${todoM} demande${todoM>1?'s':''} pas encore rentrée${todoM>1?'s':''}</label>`:''}
      <button type="button" class="btn small primary" id="dr-gen2" title="Calcule les shifts selon la rotation en gardant congés, wish, récup, off et cases modifiées à la main">Créer le planning</button></section>
    <section class="dstep"><div class="dsh"><span class="stepn">3</span><b>Publier</b></div>
      <p class="note">${n?`<span class="dn">${n} modification${n>1?'s':''} non publiée${n>1?'s':''}</span>`:'Aucune modification'}${S.draft.publishedAt?` · dernière publication ${fmtStamp(S.draft.publishedAt)}`:''}</p>
      <label class="pubsel"><span>Jusqu'à</span><select id="dr-until">${ms.map(m=>`<option value="${m}" ${m===S.pubUntil?'selected':''}>fin ${monthLabel(m).toLowerCase()}</option>`).join('')}</select></label>
      <div class="bar"><button type="button" class="btn small primary" id="dr-pub" ${nu?'':'disabled'}>Publier${nu?' ('+nu+')':''}</button><button type="button" class="btn small ghost" id="dr-reset" ${n?'':'disabled'}>Tout annuler</button></div></section>
  </div>${open?list:''}`;
}
// Demandes pas encore rentrées qui touchent un mois donné.
function draftTodoFor(m){const cfg=S.cfg;draftReqsHtml();return (S._dreqs||[]).filter(x=>x.to>=m+'-01'&&x.from<=lastDay(m)&&x.from<=cfg.end).filter(x=>{const mods=reqMods(x);
  for(const pid in mods)for(const d in mods[pid])if(d.slice(0,7)===m&&rawCode(((S.cells||{})[pid]||{})[d])!==rawCode(mods[pid][d]))return true;return false})}
function bindDraftBanner(){
  const s=$('#dr-start');if(s)s.onclick=startDraft;
  bindDraftAlerts();
  const dl=$('#dr-list');if(dl)dl.onclick=()=>{S.panels.dreqs=!panelOpen('dreqs',false);render()};
  const gm=$('#dr-genm');if(gm)gm.onchange=e=>{S.genM=e.target.value;render()};
  const inc=$('#dr-inc');if(inc)inc.onchange=()=>{S.genInc=inc.checked};
  const g2=$('#dr-gen2');if(g2)g2.onclick=()=>{const m=$('#dr-genm').value;const add=$('#dr-inc')&&$('#dr-inc').checked?draftTodoFor(m):[];
    confirmBox('Créer le planning de '+monthLabel(m).toLowerCase()+' ?',(add.length?add.length+' demande(s) pas encore rentrée(s) sont d\'abord ajoutées. ':'')+'Les shifts sont calculés selon la rotation. Tout ce qui est rentré est gardé : congés, wish, récup, off et cases modifiées à la main.','Créer le planning',()=>genMonthDraft(m,add))};
  document.querySelectorAll('[data-dpose]').forEach(b=>b.onclick=async()=>{const x=(S._dreqs||[]).find(z=>z.id===b.dataset.dpose);if(!x)return;
    const mods=reqMods(x);const patch={};for(const pid in mods){patch[pid]={};for(const d in mods[pid]){const c=mods[pid][d];patch[pid][d]=x.type==='XCH'&&!LEAVE.includes(c)&&c!=='R'?c+'*':c}}
    await saveCells(patch);toast('Ajouté au prévisionnel : '+x.pname)});
  document.querySelectorAll('[data-dskip]').forEach(b=>b.onclick=async()=>{await saveDraft({...S.draft,skip:[...(S.draft.skip||[]),b.dataset.dskip]});toast('Retirée de la liste (la demande elle-même n\'est pas supprimée)')});
  const u=$('#dr-until');if(u)u.onchange=e=>{S.pubUntil=e.target.value;render()};
  const p=$('#dr-pub');if(p)p.onclick=()=>{const until=lastDay(S.pubUntil);const nu=draftDiffs(until),rest=draftDiffs()-nu;
    confirmBox('Publier jusqu\'à fin '+monthLabel(S.pubUntil).toLowerCase()+' ?',`${nu} case(s) modifiée(s) jusqu'au ${fmtDay(until)} seront mises à jour dans le planning de toute l'équipe.${rest?` Les ${rest} modification(s) après cette date restent dans le prévisionnel, invisibles pour l'équipe.`:''} Les absences acceptées entre-temps sont conservées.`,'Publier',()=>publishDraft(until))};
  const r=$('#dr-reset');if(r)r.onclick=()=>confirmBox('Tout annuler ?','Le prévisionnel repart du planning actuel. Tes modifications non publiées seront perdues.','Tout annuler',resetDraft);
}
function confirmBox(title,text,label,fn){const m=$('#modal');
  m.innerHTML=`<div class="sheet" role="dialog" aria-modal="true"><div><h3>${esc(title)}</h3><div class="sub">${esc(text)}</div></div><div class="row"><button class="btn" data-x="close">Annuler</button><button class="btn primary" id="cf-go">${esc(label)}</button></div></div>`;
  m.hidden=false;m.querySelector('[data-x="close"]').onclick=closeSheet;$('#cf-go').onclick=async()=>{closeSheet();await fn()};$('#cf-go').focus();
}

// ---------- horodatage ----------
function fmtStamp(iso){if(!iso)return '';const t=new Date(iso);if(isNaN(t))return '';return t.getDate()+' '+MONTHS[t.getMonth()]+' à '+String(t.getHours()).padStart(2,'0')+':'+String(t.getMinutes()).padStart(2,'0')}

// ---------- échanges ----------
function reqLabel(x){
  if(x.type==='XCH'){const w=x.with?allRows().find(r=>r.id===x.with):null;return `Échange · ${DAYN[dow(x.from)]} ${fmtDay(x.from)} · <span class="chip mini ${kClass(x.mine)}">${esc(chipText(x.mine))}</span> → <span class="chip mini ${kClass(x.want)}">${esc(chipText(x.want))}</span>${w?' avec '+esc(w.name):''}`}
  return `${REQ_LABEL[x.type]||x.type} · ${fmtDay(x.from)}${x.to!==x.from?' → '+fmtDay(x.to):''} · ${x.days} j`;
}
function reqMods(x){
  const m={};
  if(x.type==='XCH'){m[x.pid]={[x.from]:x.want};if(x.with)m[x.with]={[x.from]:x.mine};return m}
  m[x.pid]={};reqDays(x).forEach(d=>m[x.pid][d]=reqCode(x.type));return m;
}
S.xg={d:'',with:'',want:''};
// ---------- petits composants ----------
function initials(n){return String(n||'?').trim().split(/\s+/).map(w=>w[0]).join('').slice(0,2).toUpperCase()}
const HUES=[350,25,45,140,175,200,225,265,300,80];
function hueOf(id){const i=S.cfg?allRows().findIndex(r=>r.id===id):-1;if(i>=0)return HUES[i%HUES.length];let h=0;for(const c of String(id))h=(h*31+c.charCodeAt(0))%HUES.length;return HUES[h]}
function calIcon(){return '<svg viewBox="0 0 24 24" width="16" height="16" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="3" y="4.5" width="18" height="17" rx="3"/><path d="M3 9.5h18M8 2.5v4M16 2.5v4"/></svg>'}
function personCard(r,attr,sel,sub){return `<button type="button" class="pcard" ${attr} aria-pressed="${!!sel}"><span class="av" style="--h:${hueOf(r.id)}">${esc(initials(r.name))}</span><span class="pn">${esc(r.name)}</span>${sub||''}<span class="ck" aria-hidden="true">✓</span></button>`}
function exchangeHtml(pid){
  const x=S.xg,cfg=S.cfg,rows=allRows();const today=todayStr();
  if(!x.d){let d=today<cfg.start?cfg.start:today;for(let i=0;i<40&&d<=cfg.end;i++){if(WORK.includes(codeOf(pid,d)))break;d=dAdd(d,1)}x.d=d}
  const mine=codeOf(pid,x.d)||'R';
  const others=rows.filter(r=>r.id!==pid&&!r.dir).map(r=>({r,c:codeOf(r.id,x.d)||'R'})).filter(o=>o.c!==mine&&!LEAVE.includes(o.c));
  const w=x.with?rows.find(r=>r.id===x.with):null;const want=w?(codeOf(w.id,x.d)||'R'):x.want;
  const ok=x.d>=cfg.start&&x.d<=cfg.end&&want&&want!==mine;
  return `<section class="panel narrow"><h3>Échanger un shift</h3>
    <div class="step"><span>Quel jour</span><div class="dates"><button type="button" class="dp" id="xg-d" value="${x.d}" min="${cfg.start}" max="${cfg.end}" data-mark="${esc(pid)}"></button><div class="xmine">Ton shift <span class="chip ${kClass(mine)}">${esc(chipText(mine))}</span> <span class="note">${esc(codeLabel(mine))}</span></div></div></div>
    <div class="step"><span>Avec qui</span>${others.length?`<div class="pgrid">${others.map(o=>personCard(o.r,`data-xw="${esc(o.r.id)}"`,x.with===o.r.id,`<span class="chip ${kClass(o.c)}">${esc(chipText(o.c))}</span>`)).join('')}</div>`:'<span class="note">Personne n\'a un shift différent ce jour-là.</span>'}</div>
    <div class="step"><span>Ou seulement un autre shift</span><div class="tiles">${[...WORK,'R'].filter(c=>c!==mine).map(c=>`<button type="button" class="tile2" data-xs="${c}" aria-pressed="${!x.with&&x.want===c}"><span class="chip ${kClass(c)}">${esc(chipText(c))}</span><span>${esc(codeLabel(c))}</span></button>`).join('')}</div></div>
    <div class="step"><span>Message</span><textarea id="xg-m" rows="2" placeholder="Ex. rendez-vous médical le matin">${esc(x.msg||'')}</textarea></div>
    ${ok?`<div class="summary xsum"><div><span class="note">${DAYN[dow(x.d)]} ${fmtDay(x.d)}</span></div><div class="xflow"><b>Toi</b> <span class="chip ${kClass(mine)}">${esc(chipText(mine))}</span> → <span class="chip ${kClass(want)}">${esc(chipText(want))}</span></div>${w?`<div class="xflow"><b>${esc(w.name)}</b> <span class="chip ${kClass(want)}">${esc(chipText(want))}</span> → <span class="chip ${kClass(mine)}">${esc(chipText(mine))}</span></div>`:''}</div>`:''}
    <div class="bar"><button class="btn primary" id="xg-go" ${ok?'':'disabled'}>Envoyer la demande</button></div></section>`;
}
function bindExchange(pid){
  const x=S.xg;const keep=()=>{const t=$('#xg-m');if(t)x.msg=t.value};
  $('#xg-d').onchange=e=>{keep();x.d=e.target.value;x.with='';x.want='';render()};
  document.querySelectorAll('[data-xw]').forEach(b=>b.onclick=()=>{keep();x.with=x.with===b.dataset.xw?'':b.dataset.xw;x.want='';render()});
  document.querySelectorAll('[data-xs]').forEach(b=>b.onclick=()=>{keep();x.want=b.dataset.xs;x.with='';render()});
  $('#xg-m').oninput=e=>{x.msg=e.target.value};
  $('#xg-go').onclick=async()=>{keep();const mine=codeOf(pid,x.d)||'R';const want=x.with?(codeOf(x.with,x.d)||'R'):x.want;
    const it={id:'x'+Date.now().toString(36)+Math.random().toString(36).slice(2,6),type:'XCH',from:x.d,to:x.d,days:1,mine,want,with:x.with||'',msg:(x.msg||'').trim(),created:new Date().toISOString()};
    if(await saveMine({...S.mine,items:[...((S.mine&&S.mine.items)||[]),it]})){S.xg={d:'',with:'',want:''};S.meTab='list';toast('Demande d\'échange envoyée')}};
}

// ---------- sélecteur de date ----------
function dpLabel(v){if(!v)return 'Choisir une date';const t=new Date(dParse(v));return DAYN[dow(v)]+'. '+t.getUTCDate()+' '+MONTHS[t.getUTCMonth()]+' '+t.getUTCFullYear()}
function hydrateDP(){document.querySelectorAll('button.dp').forEach(b=>{const v=b.value||'';if(b.dataset.h===v&&b.innerHTML)return;b.dataset.h=v;b.innerHTML=calIcon()+'<span>'+esc(b.classList.contains('rdp')?(v?fmtDay(v):'Choisir…'):dpLabel(v))+'</span>'})}
new MutationObserver(()=>hydrateDP()).observe(document.body,{childList:true,subtree:true});
function closeDP(){const p=$('#dpop');if(p)p.remove()}
function openDP(b){
  closeDP();const min=b.getAttribute('min')||'',max=b.getAttribute('max')||'',mk=b.dataset.mark||'',rf=b.dataset.rf||'';
  let view=(b.value||b.dataset.view||todayStr()).slice(0,7);const today=todayStr();
  const pop=document.createElement('div');pop.id='dpop';pop.className='dpop';pop.setAttribute('role','dialog');pop.setAttribute('aria-label','Choisir une date');
  const draw=()=>{const [y,m]=view.split('-').map(Number);const f=view+'-01';const lead=dow(f);const nd=Number(lastDay(view).slice(8));
    let g='';for(let i=0;i<lead;i++)g+='<span></span>';
    for(let k=1;k<=nd;k++){const d=view+'-'+String(k).padStart(2,'0');const dis=(min&&d<min)||(max&&d>max);const sel=d===b.value;const inr=rf&&b.value&&d>=rf&&d<=b.value;
      const c=mk&&S.cfg&&d>=S.cfg.start&&d<=S.cfg.end?(codeOf(mk,d)||''):'';const showC=c&&!(c==='R'&&dow(d)>4);
      g+=`<button type="button" class="dd ${dow(d)>4?'we':''} ${d===today?'td':''} ${sel?'sel':''} ${inr?'inr':''} ${d===rf?'rs':''}" data-d="${d}" ${dis?'disabled':''}>${k}${showC?`<i class="${kClass(c)}">${esc(chipText(c))}</i>`:''}</button>`}
    pop.innerHTML=`<div class="dph"><button type="button" class="iconbtn" data-nav="-1" aria-label="Mois précédent">‹</button><b>${MN[m-1]} ${y}</b><button type="button" class="iconbtn" data-nav="1" aria-label="Mois suivant">›</button></div>
      <div class="dpw"><span>Lu</span><span>Ma</span><span>Me</span><span>Je</span><span>Ve</span><span>Sa</span><span>Di</span></div><div class="dpg">${g}</div>
      <div class="dpf"><button type="button" class="btn small ghost" data-today>Aujourd'hui</button><button type="button" class="btn small" data-close>Fermer</button></div>`;
    pop.querySelectorAll('[data-nav]').forEach(n=>n.onclick=()=>{const [yy,mm]=view.split('-').map(Number);const t=new Date(Date.UTC(yy,mm-1+Number(n.dataset.nav),1));view=t.getUTCFullYear()+'-'+String(t.getUTCMonth()+1).padStart(2,'0');draw()});
    pop.querySelectorAll('.dd').forEach(n=>n.onclick=()=>pick(n.dataset.d));
    pop.querySelector('[data-today]').onclick=()=>{if((!min||today>=min)&&(!max||today<=max))pick(today);else{view=today.slice(0,7);draw()}};
    pop.querySelector('[data-close]').onclick=closeDP;};
  const pick=d=>{b.value=d;closeDP();hydrateDP();b.dispatchEvent(new Event('change',{bubbles:true}))};
  draw();document.body.appendChild(pop);
  if(innerWidth>640){const r=b.getBoundingClientRect();const w=pop.offsetWidth,h=pop.offsetHeight;pop.style.left=Math.max(8,Math.min(innerWidth-w-8,r.left))+'px';pop.style.top=(r.bottom+h+8<innerHeight?r.bottom+6:Math.max(8,r.top-h-6))+'px'}
  const sel=pop.querySelector('.dd.sel')||pop.querySelector('.dd:not([disabled])');if(sel)sel.focus();
}
document.addEventListener('click',e=>{const b=e.target.closest&&e.target.closest('button.dp');if(b){e.preventDefault();openDP(b);return}const p=$('#dpop');if(p&&!e.composedPath().includes(p))closeDP()});
document.addEventListener('keydown',e=>{if(e.key==='Escape')closeDP()});

// ---------- export calendrier (.ics) ----------
function icsTimes(code,d){
  const s=shifts()[code];if(!s)return null;const txt=(dow(d)>4&&s.we?s.we:s.wk)||'';
  const m=txt.match(/(\d{1,2})[:h](\d{2})\D+(\d{1,2})[:h](\d{2})/);if(!m)return null;
  return {a:m[1].padStart(2,'0')+m[2],b:m[3].padStart(2,'0')+m[4],night:/nuit/i.test(txt)};
}
function buildIcs(pid,a,b){
  const r=allRows().find(x=>x.id===pid);const L=['BEGIN:VCALENDAR','VERSION:2.0','PRODID:-//Sparfell//Planning des shifts//FR','CALSCALE:GREGORIAN','METHOD:PUBLISH','X-WR-CALNAME:Planning Sparfell','X-WR-TIMEZONE:Europe/Zurich'];
  const stamp=new Date().toISOString().replace(/[-:]/g,'').slice(0,15)+'Z';const esc2=s=>String(s).replace(/[\\;,]/g,m=>'\\'+m).replace(/\n/g,'\\n');let n=0;
  for(const d of daysBetween(a,b)){const c=codeOf(pid,d);if(!c||c==='R')continue;const D=d.replace(/-/g,'');const nt=noteOf(pid,d);
    const ev=['BEGIN:VEVENT','UID:'+pid+'-'+D+'@planning-sparfell','DTSTAMP:'+stamp];
    const t=WORK.includes(c)?icsTimes(c,d):null;
    if(t){ev.push('DTSTART;TZID=Europe/Zurich:'+D+'T'+t.a+'00');let endD=D;if(t.b<=t.a)endD=dAdd(d,1).replace(/-/g,'');ev.push('DTEND;TZID=Europe/Zurich:'+endD+'T'+t.b+'00');
      ev.push('SUMMARY:'+esc2(c+' · '+codeLabel(c)));if(t.night)nt?0:0;ev.push('DESCRIPTION:'+esc2((t.night?'Permanence de nuit jusqu\'à 06:00. ':'')+(nt||'')))}
    else{ev.push('DTSTART;VALUE=DATE:'+D,'DTEND;VALUE=DATE:'+dAdd(d,1).replace(/-/g,''),'SUMMARY:'+esc2(codeLabel(c)),'TRANSP:TRANSPARENT');if(nt)ev.push('DESCRIPTION:'+esc2(nt))}
    ev.push('END:VEVENT');L.push(...ev);n++}
  L.push('END:VCALENDAR');return {text:L.join('\r\n')+'\r\n',n,name:'planning-'+norm2(r?r.name:'perso')+'.ics'};
}
function norm2(s){return String(s).normalize('NFD').replace(/[̀-ͯ]/g,'').toLowerCase().replace(/[^a-z0-9]+/g,'-')}
const CAN_DOWNLOAD=true; // la version en ligne remplace par true
function openExport(pid){
  const cfg=S.cfg,m=$('#modal');const today=todayStr();const t0=today>cfg.start?today:cfg.start;
  const opts=[['m',`${MN[Number(S.month.slice(5))-1]} ${S.month.slice(0,4)}`,...rangeOf(S.month)],['n','À partir d\'aujourd\'hui',t0,cfg.end],['all','Tout le planning',cfg.start,cfg.end]];
  let sel='n';
  const draw=()=>{const o=opts.find(x=>x[0]===sel);const ics=buildIcs(pid,o[2],o[3]);
    m.innerHTML=`<div class="sheet" role="dialog" aria-modal="true"><div><h3>Ajouter à mon calendrier</h3><div class="sub">Calendrier iPhone et Mac, Google Agenda, Outlook…</div></div>
      <div class="pills">${opts.map(x=>`<button class="pill" data-ex="${x[0]}" aria-pressed="${sel===x[0]}">${esc(x[1])}</button>`).join('')}</div>
      <div class="summary"><b>${ics.n} événement${ics.n>1?'s':''}</b> du ${fmtDay(o[2])} au ${fmtDay(o[3])} : tes shifts avec leurs horaires, tes congés et récups sur la journée.</div>
      <p class="note"><b>iPhone</b> : l'appli Calendrier s'ouvre directement, touche « Tout ajouter ». <b>Mac</b> : le fichier s'ouvre dans Calendrier. <b>Android</b> : ouvre le fichier téléchargé avec Google Agenda. Si tu l'ajoutes à nouveau après un changement, les shifts déjà présents sont mis à jour.</p>
      ${CAN_DOWNLOAD?'':'<div class="summary warnbox">Dans cette version de test, le téléchargement est bloqué. Il fonctionnera sur la version en ligne.</div>'}
      <div class="row"><button class="btn" data-x="close">Fermer</button><button class="btn primary" id="ex-go" ${CAN_DOWNLOAD&&ics.n?'':'disabled'}>${calIcon()} Ajouter au calendrier</button></div></div>`;
    m.querySelector('[data-x="close"]').onclick=closeSheet;
    m.querySelectorAll('[data-ex]').forEach(b=>b.onclick=()=>{sel=b.dataset.ex;draw()});
    $('#ex-go').onclick=()=>{const blob=new Blob([ics.text],{type:'text/calendar;charset=utf-8'});const u=URL.createObjectURL(blob);
      const ios=/iPad|iPhone|iPod/.test(navigator.userAgent)||(navigator.platform==='MacIntel'&&navigator.maxTouchPoints>1);
      if(ios){location.href=u;setTimeout(()=>URL.revokeObjectURL(u),60000);return}
      const a=document.createElement('a');a.href=u;a.download=ics.name;document.body.appendChild(a);a.click();setTimeout(()=>{URL.revokeObjectURL(u);a.remove()},1500);toast('Fichier calendrier téléchargé : ouvre-le pour l\'ajouter')};
  };
  draw();m.hidden=false;
}

// ---------- vue horizontale sur téléphone ----------
try{S.layout=localStorage.getItem('layout')||''}catch(e){S.layout=''}
const LAND=window.matchMedia?matchMedia('(orientation: landscape) and (max-width: 899px)'):null;
function effLayout(){return S.layout||(LAND&&LAND.matches?'h':'v')}
if(LAND&&LAND.addEventListener)LAND.addEventListener('change',()=>{S.layout='';try{localStorage.removeItem('layout')}catch(e){}render()});
function setLayout(v){S.layout=v;try{localStorage.setItem('layout',v)}catch(e){}render()}

// ---------- mode clair / sombre ----------
(function(){
  const root=document.documentElement;let t='';try{t=localStorage.getItem('theme')||''}catch(e){}
  const sys=()=>window.matchMedia&&matchMedia('(prefers-color-scheme: dark)').matches?'dark':'light';
  const apply=v=>{root.dataset.theme=v;document.querySelectorAll('[data-th]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.th===v))};
  apply(t||sys());
  document.querySelectorAll('[data-th]').forEach(b=>b.onclick=()=>{apply(b.dataset.th);try{localStorage.setItem('theme',b.dataset.th)}catch(e){}});
  if(!t&&window.matchMedia)matchMedia('(prefers-color-scheme: dark)').addEventListener('change',()=>{let s='';try{s=localStorage.getItem('theme')||''}catch(e){}if(!s)apply(sys())});
})();

// ---------- prévisionnel : demandes à rentrer ----------
function draftReqsHtml(){
  if(!S.canEdit)return '';const rows=allRows(),today=todayStr(),cfg=S.cfg;const out=[];
  for(const r of S.reqs||[]){const p=rows.find(x=>x.id===r.pid);for(const x of r.items||[]){const d=decisionOf(x.id);
    if(x.to<today||(d&&d.status==='no')||((S.draft&&S.draft.skip)||[]).includes(x.id))continue;out.push({...x,uid:r.uid,pid:r.pid,pname:p?p.name:'Inconnu',dec:d})}}
  out.sort((a,b)=>a.from.localeCompare(b.from));S._dreqs=out;
  const state=x=>{if(x.from>cfg.end)return 'later';const mods=reqMods(x);let all=0,ok=0;
    for(const pid in mods)for(const d in mods[pid]){all++;if(rawCode(((S.cells||{})[pid]||{})[d])===rawCode(mods[pid][d]))ok++}
    return !all?'later':ok===all?'in':'todo'};
  const todo=out.filter(x=>state(x)==='todo').length;S._dreqTodo=todo;
  return `<section class="panel dreqs dlist"><div class="bar" style="justify-content:space-between"><b>Demandes à rentrer</b><span class="note">en attente ou acceptées</span></div>
    ${out.length?`<div class="list">${out.map(x=>{const st=state(x);return `<div class="it req"><span class="chip ${x.type==='XCH'?'k-XCH':kClass(x.type)}">${x.type==='XCH'?'⇄':esc(chipText(x.type))}</span>
      <div class="when"><b style="color:var(--fg)">${esc(x.pname)}</b> · ${reqLabel(x)}${x.msg?`<div class="msg">« ${esc(x.msg)} »</div>`:''}<div class="stamp">${x.dec?'acceptée':'en attente de réponse'} · envoyée le ${fmtStamp(x.created)}</div></div>
      <div class="stc">${st==='in'?'<span class="st ok">Dans le prévisionnel</span>':st==='later'?'<span class="note">Mois pas encore préparé</span>':`<button class="btn small" data-dpose="${esc(x.id)}">Mettre dans le prévisionnel</button>`}</div><button class="xdel" data-dskip="${esc(x.id)}" title="Retirer de cette liste" aria-label="Retirer">×</button></div>`}).join('')}</div>`:'<p>Aucune demande à venir.</p>'}
    <p class="note">Mettre une demande dans le prévisionnel ne lui répond pas : l'accepter ou la refuser se fait toujours dans l'onglet Demandes.</p></section>`;
}

// ---------- création automatique, réinitialisation, retrait d'un mois ----------
function monthDays(m){return daysBetween(m+'-01',lastDay(m))}
// Recalcule un mois selon la rotation en gardant congés, wish, récup, off et (si keepManual) les shifts fixés à la main.
function regenMonth(cells,m,keepManual){
  const cfg=S.cfg;const base=JSON.parse(JSON.stringify(cells||{}));const days=monthDays(m).filter(d=>d>=cfg.start&&d<=cfg.end);
  if(!days.length)return cells;
  for(const id in base)for(const d of days){const v=base[id][d];if(!v)continue;const c=rawCode(v);
    const keep=LEAVE.includes(c)||(String(v).endsWith('*')&&(keepManual||c==='R'));if(!keep)delete base[id][d]}
  const gen=generate(cfg,base,days[0]);const out=JSON.parse(JSON.stringify(cells||{}));
  for(const id in gen)for(const d of days){out[id]=out[id]||{};if(gen[id][d]!==undefined)out[id][d]=gen[id][d]}
  return out;
}
async function genMonthDraft(m,add){
  const base=clone(S.draft.cells);
  for(const x of add||[]){const mods=reqMods(x);for(const pid in mods)for(const d in mods[pid]){if(d.slice(0,7)!==m)continue;const c=mods[pid][d];base[pid]=base[pid]||{};base[pid][d]=x.type==='XCH'&&!LEAVE.includes(c)&&c!=='R'?c+'*':c}}
  const cells=regenMonth(base,m,true);const blank=(S.draft.blank||[]).filter(x=>x!==m);
  await saveDraft({...S.draft,cells,blank});toast('Planning de '+monthLabel(m).toLowerCase()+' créé dans le prévisionnel');
}
function openReset(m){
  const cfg=S.cfg;const m0=m+'-01';
  if(cfg.locked&&m0<=cfg.locked){toast('Ce mois fait partie de la période importée : modifie-le case par case');return}
  const draft=S.mode==='draft';const md=$('#modal');let opt='keep';
  const draw=()=>{md.innerHTML=`<div class="sheet" role="dialog" aria-modal="true"><div><h3>Réinitialiser ${monthLabel(m).toLowerCase()}</h3><div class="sub">${draft?'Dans le prévisionnel : l\'équipe ne voit rien tant que tu ne publies pas.':'Attention : c\'est le planning de l\'équipe, le changement est visible tout de suite.'}</div></div>
    <div class="tiles" style="grid-template-columns:1fr">
      <button class="tile2" data-ro="keep" aria-pressed="${opt==='keep'}"><span>↺</span><span><b>Recalculer selon la rotation</b><br><span class="note">Garde les congés, wish, récup et off. Les shifts modifiés à la main sont recalculés et les notes du mois effacées.</span></span></button>
      ${draft?`<button class="tile2" data-ro="clear" aria-pressed="${opt==='clear'}"><span>▢</span><span><b>Vider le mois</b><br><span class="note">Toutes les cases redeviennent blanches, congés et notes compris. Tu pourras tout rentrer à nouveau puis créer le planning.</span></span></button>`:''}
    </div>
    <div class="row"><button class="btn" data-x="close">Annuler</button><button class="btn primary" id="rs-go">Réinitialiser</button></div></div>`;
    md.querySelector('[data-x="close"]').onclick=closeSheet;md.querySelectorAll('[data-ro]').forEach(b=>b.onclick=()=>{opt=b.dataset.ro;draw()});
    $('#rs-go').onclick=async()=>{closeSheet();
      const notes=clone(S.draft.notes);for(const id in notes)for(const d of monthDays(m))delete notes[id][d];
      if(opt==='clear'){const cells=JSON.parse(JSON.stringify(S.draft.cells||{}));for(const id in cells)for(const d of monthDays(m))delete cells[id][d];
        await saveDraft({...S.draft,cells,notes,blank:[...new Set([...(S.draft.blank||[]),m])].sort()});toast(monthLabel(m)+' vidé');return}
      const cells=regenMonth(S.cells,m,false);
      if(draft){await saveDraft({...S.draft,cells,notes,blank:(S.draft.blank||[]).filter(x=>x!==m)})}
      else await save('grid',{cells,notes:S.notes||{}});
      toast(monthLabel(m)+' recalculé selon la rotation')}};
  draw();md.hidden=false;
}
// Retire le dernier mois publié du planning de l'équipe ; le prévisionnel le garde (non publié).
async function removeLastMonth(m){
  S._syncing=true;try{
  const live=S._cfg;const prevEnd=dAdd(m+'-01',-1);if(prevEnd<live.start)return;
  const days=monthDays(m);const lc=clone(S._cells),ln=clone(S._notes);
  const keepC={},keepN={};
  for(const id in lc)for(const d of days)if(lc[id][d]!==undefined){(keepC[id]=keepC[id]||{})[d]=lc[id][d];delete lc[id][d]}
  for(const id in ln)for(const d of days)if(ln[id][d]!==undefined){(keepN[id]=keepN[id]||{})[d]=ln[id][d];delete ln[id][d]}
  const mode=S.mode;S.mode='';
  await save('config',{...live,end:prevEnd});await save('grid',{cells:lc,notes:ln});
  // Prévisionnel : on garde le mois (ou on le crée) et il redevient « non publié ».
  const d=S.draft||{cells:clone(S._cells),notes:clone(S._notes),base:{cells:clone(S._cells),notes:clone(S._notes)},startedAt:new Date().toISOString()};
  const cells=clone(d.cells),notes=clone(d.notes),base={cells:clone((d.base||{}).cells),notes:clone((d.base||{}).notes)};
  for(const id in keepC)for(const day in keepC[id]){cells[id]=cells[id]||{};if(cells[id][day]===undefined)cells[id][day]=keepC[id][day]}
  for(const id in keepN)for(const day in keepN[id]){notes[id]=notes[id]||{};if(notes[id][day]===undefined)notes[id][day]=keepN[id][day]}
  for(const id in base.cells)for(const day of days)delete base.cells[id][day];
  for(const id in base.notes)for(const day of days)delete base.notes[id][day];
  await saveDraft({...d,cells,notes,base,end:d.end&&d.end>live.end?d.end:live.end});
  S.mode=mode;S.month=prevEnd.slice(0,7);render();
  toast(monthLabel(m)+' retiré du planning de l\'équipe. Il reste dans le prévisionnel.');
  }finally{S._syncing=false}
}

// ---------- le prévisionnel suit les changements faits dans le planning publié ----------
// Une case modifiée dans l'onglet Planning (après la création du prévisionnel) est recopiée dans le prévisionnel,
// sauf si cette même case a aussi été modifiée dans le prévisionnel : dans ce cas, la version du prévisionnel est gardée.
function syncDraftFromLive(){
  // Les mois déjà publiés font foi : le prévisionnel en est toujours la copie exacte (cases + notes)
  const d=S.draft;if(!d||!S._cells||!S._cfg||S._syncing||!S.db)return;
  const end=S._cfg.end;if(!end)return;
  const cells=clone(d.cells||{}),notes=clone(d.notes||{}),base={cells:clone((d.base||{}).cells||{}),notes:clone((d.base||{}).notes||{})};
  let ch=false;
  const sync=(src,dst,bs)=>{const ids=new Set([...Object.keys(src),...Object.keys(dst),...Object.keys(bs)]);
    for(const p of ids){const days=new Set([...Object.keys(src[p]||{}),...Object.keys(dst[p]||{}),...Object.keys(bs[p]||{})]);
      for(const day of days){if(day>end)continue;const lv=(src[p]||{})[day]||'';
        for(const t of [dst,bs]){const cv=(t[p]||{})[day]||'';if(String(cv)===String(lv))continue;ch=true;
          if(lv){t[p]=t[p]||{};t[p][day]=lv}else if(t[p])delete t[p][day]}}}};
  sync(S._cells,cells,base.cells);sync(S._notes||{},notes,base.notes);
  if(!ch)return;
  S._syncing=true;saveDraft({...d,cells,notes,base}).finally(()=>{S._syncing=false});
}
// ---------- rendu ----------
const MN=['Janvier','Février','Mars','Avril','Mai','Juin','Juillet','Août','Septembre','Octobre','Novembre','Décembre'];
const LEAVE_TYPES=[['V','Vacances'],['W','Wish'],['RECUP','Récup'],['MAL','Maladie'],['FORM','Formation'],['O','Funérailles'],['CM','Congé maternité'],['D','Déménagement'],['DP','Déplacement']];
function todayStr(){const n=new Date();return n.getFullYear()+'-'+String(n.getMonth()+1).padStart(2,'0')+'-'+String(n.getDate()).padStart(2,'0')}
function monthsList(){const out=[];let m=S.cfg.start.slice(0,7);while(m<=S.cfg.end.slice(0,7)){out.push(m);m=nextMonth(m)}return out}
function nextMonth(m){const [y,mm]=m.split('-').map(Number);return mm===12?(y+1)+'-01':y+'-'+String(mm+1).padStart(2,'0')}
function lastDay(m){const [y,mm]=m.split('-').map(Number);return dFmt(Date.UTC(y,mm,0))}
function monthLabel(m){const [y,mm]=m.split('-').map(Number);return MN[mm-1]+' '+y}
function codeOf(id,d){return rawCode(((S.cells||{})[id]||{})[d])}
function codeLabel(c){return CODE_LABEL[c]||(shifts()[c]||{}).label||c}
function kClass(c){return ['W','WO','TOT','ADM','MT','PERM','R','V','F','RECUP','MAL','O','CM','D','DP'].includes(c)?'k-'+c:'k-X'}

function render(){
  const ae=document.activeElement;if(ae&&ae.classList&&ae.classList.contains('rnote')){S.pendingRender=true;return}
  S.mode=(S.view==='draft'&&S.canEdit)?'draft':'';
  if(!S.cfg){
    $('#main').innerHTML=S.loaded?`<div class="empty">Le planning n'est pas encore créé.${S.canEdit?'<br><br><button class="btn primary" id="init">Importer le planning de départ</button>':' Le manager doit l\'initialiser.'}</div>`:`<div class="empty">${S.slow?'Le planning ne répond pas encore. Vérifie ta connexion.':'Chargement du planning…'}</div>`;
    const b=$('#init');if(b)b.onclick=importSeed;return;
  }
  renderWho();
  $('#tab-admin').hidden=!S.canEdit;$('#tab-req').hidden=!S.canEdit;$('#tab-draft').hidden=!S.canEdit;
  if(S.canEdit){syncFuture();syncDraftFromLive()}
  const pc=S.canEdit?pendingCount():0;$('#tab-req').innerHTML='Demandes'+(pc?` <span class="badge">${pc}</span>`:'');
  document.querySelectorAll('.tabs button').forEach(b=>b.setAttribute('aria-selected',b.dataset.v===S.view));
  if(S.view==='stats')return renderStats();
  if(S.view==='me')return renderMe();
  if(S.view==='req'&&S.canEdit)return renderReq();
  if(S.view==='admin'&&S.canEdit)return renderAdmin();
  if(S.view==='draft'&&S.canEdit&&!S.draft){$('#main').innerHTML=draftBanner();bindDraftBanner();return}
  renderPlanning();
}
function legendHtml(){
  const sh=shifts();const t=(k,txt,sub)=>`<span class="lg"><span class="chip ${kClass(k)}">${txt}</span><span>${sub}</span></span>`;
  return `<div class="legend">${Object.entries(sh).map(([k,v])=>t(k,esc(k),`<span class="hrs"><b>${esc(v.wk)}</b>${v.we?' · WE '+esc(v.we):''}</span>`)).join('')}
  ${t('V','V','Vacances')}${t('W','W','Wish')}${t('RECUP','R','Récup')}${t('R','R','Repos')}${t('MAL','MAL','Maladie')}${t('F','F','Férié')}${t('O','O','Funérailles')}${t('CM','CM','Congé maternité')}${t('D','D','Déménagement')}${t('DP','DP','Déplacement')}<span class="lg"><span class="chip has-note" style="position:relative;background:var(--k-we)"></span><span>Note</span></span></div>`;
}
function isBlankDay(d){return S.mode==='draft'&&S.draft&&(S.draft.blank||[]).includes(d.slice(0,7))}
function cellHtml(r,d,extra){
  if(isFutureDay(d)){const fv=((S.future||{})[r.id]||{})[d]||'';const c=rawCode(fv);
    return `<td class="k ${c?kClass(c):'k-blank'} ${dow(d)>4?'we':''} ${extra||''}" title="${esc(r.name)} · ${fmtDay(d)} : ${c?esc(codeLabel(c))+' (accepté, pas encore publié)':'pas encore publié'}"><span class="cell">${c&&!(c==='R'&&dow(d)>4)?esc(chipText(c)):''}</span></td>`}
  if(r.from&&d<r.from)return `<td class="k k-out ${extra||''}" title="${esc(r.name)} : pas encore arrivé(e)"></td>`;
  const v=((S.cells||{})[r.id]||{})[d]||'';const blank=!v;const code=blank?'':(rawCode(v)||'R');const nt=noteOf(r.id,d);
  const txt=blank||(code==='R'&&dow(d)>4)?'':esc(chipText(code));
  const lab=esc(r.name)+', '+DAYN[dow(d)]+' '+fmtDay(d)+' : '+esc(codeLabel(code))+(nt?' — '+esc(nt):'');
  const cls=['k',blank?'k-blank':kClass(code),dow(d)>4?'we':'',d===todayStr()?'today':'',String(v).endsWith('*')?'manual':'',nt?'has-note':'',isDiff(r.id,d)?'diff':'',extra||''].join(' ');
  const tt=nt?` data-note="${esc(nt)}"`:` title="${lab}"`;
  const inner=S.canEdit||nt?`<button class="cell" data-p="${esc(r.id)}" data-d="${d}"${tt} aria-label="${lab}">${txt}</button>`:`<span class="cell"${tt}>${txt}</span>`;
  return `<td class="${cls}">${inner}</td>`;
}
function dotHtml(k){return k.bad.length?'<span class="dot bad">!</span>':k.warn.length?'<span class="dot warn">!</span>':'<span class="dot ok"></span>'}
// Couverture du jour, façon « cockpit » : qui fait quoi aujourd'hui.
function covToday(){
  const cfg=S.cfg,today=todayStr();if(today<cfg.start||today>cfg.end)return '';
  const rows=allRows();const sh=shifts();const grp={};const off=[];
  for(const r of rows){const c=codeOf(r.id,today)||'R';
    if(WORK.includes(c)){(grp[c]=grp[c]||[]).push(r.name)}
    else if(c!=='R')off.push(r.name+' ('+codeLabel(c).toLowerCase()+')');
    else if(dow(today)<5)off.push(r.name+' (repos)');
  }
  const order=Object.keys(sh).filter(c=>grp[c]);
  if(!order.length&&!off.length)return '';
  return `<section class="card covstrip"><h3><span class="dday">${DAYN[dow(today)]} ${new Date(dParse(today)).getUTCDate()} ${MN[Number(today.slice(5,7))-1].toLowerCase()}</span> · aujourd'hui</h3>
    <div class="covrow">${order.map(c=>`<div class="covgrp"><span class="chip ${kClass(c)}">${esc(chipText(c))}</span><span class="names">${esc(grp[c].join(' · '))}</span></div>`).join('')}</div>
    ${off.length?`<div class="covoff">Absents : ${esc(off.join(' · '))}</div>`:''}</section>`;
}
function renderPlanning(){
  const cfg=S.cfg,rows=allRows();
  const months=S.mode==='draft'?monthsList():[...monthsList(),...futureMonths()];
  const fut=S.mode!=='draft'&&S.month>cfg.end.slice(0,7);
  // Mois à venir : on mélange les absences acceptées pour le contrôle du nombre d'absents.
  const cells=(()=>{const c=S.cells||{};if(S.mode==='draft')return c;const out={...c};for(const p in S.future||{})out[p]={...(c[p]||{}),...S.future[p]};return out})();
  if(!S.month||!months.includes(S.month)){const t=todayStr().slice(0,7);S.month=months.includes(t)?t:months[0]}
  if(S.pview==='day')return renderDayView();
  const wk=S.pview==='week';const today=todayStr();
  if(wk){S.pday=clampDay(S.pday||today);S.month=S.pday.slice(0,7)}
  const mi=months.indexOf(S.month);
  let a=S.month+'-01',b=lastDay(S.month);
  if(wk){a=mondayOf(S.pday);b=dAdd(a,6)}
  const wa=a,wb=b;
  if(a<cfg.start)a=cfg.start;if(b>cfg.end&&!fut)b=cfg.end;
  const days=daysBetween(a,b);
  // Mois vierge du prévisionnel : seule l'alerte du nombre d'absents compte avant la création.
  const empty=d=>isBlankDay(d)||isFutureDay(d)||cfg.people.every(p=>!((cells[p.id]||{})[d]));
  const checks=days.map(d=>{const k=filtered(checkDay(cfg,cells,d),d);if(!empty(d))return k;const f=a=>a.filter(x=>/absents/.test(x));return {...k,bad:f(k.bad),warn:f(k.warn)}});
  const [y,mm]=S.month.split('-').map(Number);
  let h=(S.mode==='draft'?draftBanner():'')+`<div class="toolbar">
    <div class="monthnav"><button class="iconbtn" id="prev" aria-label="${wk?'Semaine':'Mois'} précédent${wk?'e':''}" ${(wk?wa<=cfg.start:mi<=0)?'disabled':''}>‹</button>
    <h2>${wk?`${new Date(dParse(wa)).getUTCDate()} – ${new Date(dParse(wb)).getUTCDate()} <span>${MN[new Date(dParse(wb)).getUTCMonth()].toLowerCase()}</span>`:`${MN[mm-1]} <span>${y}</span>`}</h2>
    <button class="iconbtn" id="next" aria-label="${wk?'Semaine':'Mois'} suivant${wk?'e':''}" ${(wk?wb>=cfg.end:mi>=months.length-1)?'disabled':''}>›</button></div>
    ${wk?`<span class="note">Semaine ${isoWeek(wa)}</span>`:''}
    ${!wk&&S.canEdit&&S.mode==='draft'&&mi===months.length-1?`<button class="btn small add" id="mkmonth">＋ Préparer ${monthLabel(nextMonth(S.month))}</button>`:''}
    ${!wk&&S.canEdit&&S.mode!=='draft'&&S.month===cfg.end.slice(0,7)&&monthsList().length>1&&!(cfg.locked&&S.month+'-01'<=cfg.locked)?`<button class="btn small ghost rmbtn" id="rmmonth" title="Retirer ce mois du planning de l'équipe">× Retirer ${monthLabel(S.month).toLowerCase()}</button>`:''}
    ${(wk?(today>=cfg.start&&today<=cfg.end&&mondayOf(today)!==wa):(months.includes(today.slice(0,7))&&S.month!==today.slice(0,7)))?'<button class="btn small" id="gotoday">Aujourd\'hui</button>':''}
    <span class="sp"></span>${viewSeg()}
    <button class="btn small only-sm" id="lay" title="Changer l'orientation du planning">${effLayout()==='h'?'↕ Vertical':'⟷ Horizontal'}</button>
    <span class="seesel"><label class="note" for="hlsel">Voir</label>
    <select id="hlsel"><option value="">Toute l'équipe</option>${rows.map(r=>`<option value="${esc(r.id)}" ${S.hl===r.id?'selected':''}>${esc(r.name)}</option>`).join('')}</select></span>
  </div>${!wk&&S.month===today.slice(0,7)?covToday():''}${fut?`<div class="futnote"><b>${monthLabel(S.month)} n'est pas encore publié.</b> Seuls les congés, wish, récup et off déjà acceptés apparaissent, pour anticiper les demandes.</div>`:''}`;
  // grille large
  let hg=`<table class="mgrid"><colgroup><col class="c-name">${days.map(()=>'<col>').join('')}</colgroup><thead><tr><th class="corner">${S.canEdit&&S.mode==='draft'?`<button type="button" class="rstbtn" data-rst title="Réinitialiser ${monthLabel(S.month).toLowerCase()}" aria-label="Réinitialiser le mois">↺</button>`:''}</th>`;
  days.forEach(d=>{const ho=holiday(d);hg+=`<th class="${dow(d)>4?'we':''} ${ho?'hol':''} ${dow(d)===0?'mon':''} ${d===today?'today':''}" title="${ho?esc(ho.label):''}"><span class="dn">${ho?'férié':DAYN[dow(d)].slice(0,2)}</span><span class="dd">${new Date(dParse(d)).getUTCDate()}</span></th>`});
  hg+='</tr></thead><tbody>';
  for(const r of rows){
    hg+=`<tr class="${r.dir?'dir':''} ${S.hl===r.id?'hl':''} ${S.hl&&S.hl!==r.id?'dim':''}"><th class="name" scope="row">${esc(r.name)}</th>${days.map(d=>cellHtml(r,d,dow(d)===0?'mon':'')).join('')}</tr>`;
  }
  hg+=`<tr class="cov"><th class="name" scope="row">Contrôle</th>${days.map((d,i)=>`<td class="${dow(d)===0?'mon':''}" title="${esc([...checks[i].bad,...checks[i].warn].join(' · '))}">${dotHtml(checks[i])}</td>`).join('')}</tr></tbody></table>`;
  // grille étroite
  let vg=`<table><colgroup><col class="c-day">${rows.map(()=>'<col>').join('')}<col class="c-chk"></colgroup><thead><tr><th class="corner">${S.canEdit&&S.mode==='draft'?`<button type="button" class="rstbtn" data-rst title="Réinitialiser ${monthLabel(S.month).toLowerCase()}" aria-label="Réinitialiser le mois">↺</button>`:''}</th>${rows.map(r=>`<th class="${r.dir?'dir':''} ${S.hl===r.id?'hl':''}" scope="col"><span>${esc(r.name)}</span></th>`).join('')}<th></th></tr></thead><tbody>`;
  days.forEach((d,i)=>{vg+=`<tr class="${dow(d)>4?'we':''} ${d===today?'today':''} ${dow(d)===0&&i>0?'mon':''}"><th class="day" scope="row"><small>${DAYN[dow(d)].slice(0,2)}</small>${new Date(dParse(d)).getUTCDate()}</th>${rows.map(r=>cellHtml(r,d,(r.dir?'dir ':'')+(S.hl===r.id?'hl':''))).join('')}<td class="chk" title="${esc([...checks[i].bad,...checks[i].warn].join(' · '))}">${dotHtml(checks[i])}</td></tr>`});
  vg+='</tbody></table>';
  const al=days.map((d,i)=>({d,k:checks[i]})).filter(x=>x.k.bad.length||x.k.warn.length);
  h+=`<div class="plwrap"><div class="plmain">${S.mode==='draft'&&!wk?prevMonthHtml():''}<section class="card ${S.mode==='draft'?'draftcard':''}"><div class="board ${wk?'wkview':''} ${effLayout()==='h'?'force-h':'force-v'}"><div class="hgrid">${hg}</div><div class="vgrid">${vg}</div></div>
  ${al.length?`<ul class="alerts">${al.map(({d,k})=>`<li><b>${DAYN[dow(d)]} ${new Date(dParse(d)).getUTCDate()}</b>${k.bad.map(x=>`<span class="a-bad">${esc(x)}</span>`).concat(k.warn.map(x=>`<span class="a-warn">${esc(x)}</span>`)).join('')}</li>`).join('')}</ul>`:(fut?'':'<div class="allok">Tous les jours du mois sont couverts.</div>')}</section></div>${fut?'':recapHtml(days)}</div>${S.mode==='draft'&&S.draft?draftAlertsHtml():''}`;
  $('#main').innerHTML=h;
  const go=m=>{S.month=m;S.pday=null;render()};
  if(wk){$('#prev').onclick=()=>{S.pday=dAdd(wa,-7)<cfg.start?cfg.start:dAdd(wa,-7);render()};$('#next').onclick=()=>{S.pday=dAdd(wa,7);render()}}
  else{$('#prev').onclick=()=>go(months[mi-1]);$('#next').onclick=()=>go(months[mi+1])}
  const pmd=document.querySelector('details.prevm');if(pmd)pmd.ontoggle=()=>{S.prevOpen=pmd.open};
  bindViewSeg();
  if(S.mode==='draft')bindDraftBanner();
  const ly=$('#lay');if(ly)ly.onclick=()=>setLayout(effLayout()==='h'?'v':'h');
  const mk=$('#mkmonth');if(mk)mk.onclick=()=>{mk.disabled=true;createNextMonth()};
  const rm=$('#rmmonth');if(rm)rm.onclick=()=>confirmBox('Retirer '+monthLabel(S.month).toLowerCase()+' ?',`Le mois disparaît du planning de l'équipe (shifts et notes de ${monthLabel(S.month).toLowerCase()}). ${S.draft?'Il reste dans le prévisionnel, que tu pourras republier.':'Il est gardé dans le prévisionnel, que tu pourras republier.'}`,'Retirer',()=>removeLastMonth(S.month));
  document.querySelectorAll('[data-rst]').forEach(b=>b.onclick=()=>openReset(S.month));
  const gt=$('#gotoday');if(gt)gt.onclick=()=>{if(wk){S.pday=today;render()}else go(today.slice(0,7))};
  $('#hlsel').onchange=e=>{S.hl=e.target.value;try{localStorage.setItem('hl',S.hl)}catch(_){}render()};
  document.querySelectorAll('button.cell').forEach(b=>b.onclick=ev=>{if(S.skipClick)return;hideTip();S.canEdit?openWheel(b,null,ev.detail===0):openSheet(b.dataset.p,b.dataset.d)});
}
// Une note sur la case d'une personne valide les alertes qui la concernent ce jour-là.
function filtered(k,d){
  const skip=allRows().filter(r=>noteOf(r.id,d)).map(r=>r.name+' : ');
  const f=a=>a.filter(x=>!skip.some(p=>x.startsWith(p))&&!isApproved(d,x));
  return {...k,bad:f(k.bad),warn:f(k.warn)};
}


// ---------- vues Jour / Semaine / Mois (style « cockpit ») ----------
S.pview=S.pview||'month';
const DAYFULL=['Lundi','Mardi','Mercredi','Jeudi','Vendredi','Samedi','Dimanche'];
function viewSeg(){return `<div class="segtabs vseg" role="group" aria-label="Affichage">${[['day','Jour'],['week','Semaine'],['month','Mois']].map(([k,l])=>`<button type="button" data-pv2="${k}" aria-pressed="${S.pview===k}">${l}</button>`).join('')}</div>`}
function bindViewSeg(){document.querySelectorAll('[data-pv2]').forEach(b=>b.onclick=()=>{
  const v=b.dataset.pv2;if(v===S.pview)return;
  if(v!=='month'&&!S.pday){const t=todayStr();S.pday=S.month&&S.month!==t.slice(0,7)?S.month+'-01':t}
  if(v==='month'&&S.pday)S.month=S.pday.slice(0,7);
  S.pview=v;render()})}
function clampDay(d){const c=S.cfg;return d<c.start?c.start:d>c.end?c.end:d}
function isoWeek(s){const t=new Date(dParse(s));const day=(t.getUTCDay()+6)%7;t.setUTCDate(t.getUTCDate()-day+3);const f=new Date(Date.UTC(t.getUTCFullYear(),0,4));return 1+Math.round(((t-f)/864e5-3+((f.getUTCDay()+6)%7))/7)}
function hrsOf(c,d){const s=shifts()[c];if(!s)return null;const txt=(dow(d)>4&&s.we?s.we:s.wk)||'';
  const m=txt.match(/(\d{1,2})[:h](\d{2})\D+(\d{1,2})[:h](\d{2})/);const clean=txt.replace(/ \+ nuit.*/,'');
  if(!m)return {txt:clean};return {a:+m[1]+m[2]/60,b:+m[3]+m[4]/60,night:/nuit/i.test(txt),txt:clean}}
function longDay(d){const t=new Date(dParse(d));return DAYFULL[dow(d)]+' '+t.getUTCDate()+' '+MN[t.getUTCMonth()].toLowerCase()}

function renderDayView(){
  const cfg=S.cfg,rows=allRows(),today=todayStr();
  const d=S.pday=clampDay(S.pday||today);S.month=d.slice(0,7);
  const k=filtered(checkDay(cfg,S.cells||{},d),d);
  const H0=6,H1=24,pct=h=>(Math.min(Math.max(h,H0),H1)-H0)/(H1-H0)*100;
  const ticks=[6,8,10,12,14,16,18,20,22,24].map(h=>`<span style="left:${pct(h)}%">${String(h).padStart(2,'0')}h</span>`).join('');
  const grp={};
  const rowsH=rows.map(r=>{
    const raw=codeOf(r.id,d);const c=raw||'R';const nt=noteOf(r.id,d);let bar='',sub=r.dir?'Direction':'';
    const lab=`${esc(r.name)} · ${esc(codeLabel(c))}${nt?' — '+esc(nt):''}`;
    const tag=`data-p="${esc(r.id)}" data-d="${d}" title="${lab}"`;
    if(WORK.includes(c)){(grp[c]=grp[c]||[]).push(r.name);
      const t=hrsOf(c,d)||{};const a=t.a!=null?t.a:9;let b=t.b!=null?t.b:18;if(b<=a)b=24;
      bar=`<button type="button" class="tbar ${kClass(c)} ${nt?'has-note':''}" ${tag} style="left:${pct(a)}%;width:${pct(b)-pct(a)}%"><b>${esc(chipText(c))}</b><span>${esc(t.txt||'')}</span></button>${t.night?`<span class="tnight" style="left:${pct(b)}%" title="Permanence de nuit jusqu'à 06:00"></span>`:''}`;
    }else if(!raw){bar=`<button type="button" class="tbar rest" ${tag}></button>`}
    else if(c==='R'){bar=`<button type="button" class="tbar rest" ${tag}>Repos</button>`}
    else{bar=`<button type="button" class="tbar full ${kClass(c)} ${nt?'has-note':''}" ${tag}><b>${esc(chipText(c))}</b><span>${esc(codeLabel(c))}</span></button>`;if(!sub)sub=codeLabel(c)}
    if(nt&&!sub)sub=nt;
    return `<div class="tlrow ${r.dir?'dir':''} ${S.hl===r.id?'hl':''}"><span class="tlname"><b>${esc(r.name)}</b>${sub?`<small>${esc(sub)}</small>`:''}</span><div class="tltrack">${bar}</div></div>`;
  }).join('');
  let now='';
  if(d===today){const n=new Date();const h=n.getHours()+n.getMinutes()/60;if(h>=H0&&h<=H1)now=`<div class="tnow" style="--p:${pct(h)/100}"><span>${String(n.getHours()).padStart(2,'0')}:${String(n.getMinutes()).padStart(2,'0')}</span></div>`}
  const order=Object.keys(shifts()).filter(c=>WORK.includes(c));
  const cover=`<section class="panel"><h3>Couverture du jour</h3><div class="covgrid">${order.map(c=>`<div class="covbox ${kClass(c)}"><span class="c">${esc(c)}</span><b>${(grp[c]||[]).length}</b><small>${esc((grp[c]||[]).join(', ')||'personne')}</small></div>`).join('')}</div>
    ${k.bad.length||k.warn.length?`<ul class="covalerts">${k.bad.map(x=>`<li class="a-bad">${esc(x)}</li>`).join('')}${k.warn.map(x=>`<li class="a-warn">${esc(x)}</li>`).join('')}</ul>`:'<span class="covok">✓ Tous les créneaux sont couverts</span>'}</section>`;
  let todo='';
  if(S.canEdit){const all=[];for(const r of S.reqs||[]){const p=rows.find(x=>x.id===r.pid);for(const x of r.items||[])if(!decisionOf(x.id))all.push({...x,uid:r.uid,pid:r.pid,pname:p?p.name:'Inconnu'})}
    all.sort((a,b)=>a.from.localeCompare(b.from));
    todo=`<section class="panel"><div class="bar"><h3>À traiter</h3>${all.length?`<span class="badge on">${all.length}</span>`:''}</div>
      ${all.length?all.slice(0,4).map(x=>`<div class="ti"><div><b>${esc(x.pname)}</b> <span class="note">${x.type==='XCH'?'Échange':esc(REQ_LABEL[x.type]||x.type)}</span></div><div class="tw">${reqLabel(x)}</div>
        <div class="bar"><button class="btn small primary" data-tok="${esc(x.id)}">Accepter</button><button class="btn small" data-tpv="${esc(x.id)}">Voir</button><button class="btn small ghost" data-tno="${esc(x.id)}">Refuser</button></div></div>`).join('')+(all.length>4?`<button class="btn small ghost" id="tall">Voir les ${all.length} demandes</button>`:''):'<p>Aucune demande en attente.</p>'}</section>`;
    S._todo=all;}
  const prev=d>cfg.start?dAdd(d,-1):'',next=d<cfg.end?dAdd(d,1):'';
  const short=x=>DAYN[dow(x)].replace(/^./,m=>m.toUpperCase())+' '+new Date(dParse(x)).getUTCDate();
  const h=(S.mode==='draft'?draftBanner():'')+`<div class="toolbar dayhead">
    <div class="dtitle"><span class="eyebrow">${d===today?"Aujourd'hui · ":''}semaine ${isoWeek(d)}</span><h2>${esc(longDay(d))}</h2></div>
    <span class="sp"></span>${viewSeg()}
    <div class="daynav"><button class="btn small" id="dprev" ${prev?'':'disabled'}>‹ ${prev?short(prev):''}</button>${d!==today&&today>=cfg.start&&today<=cfg.end?'<button class="btn small" id="dtoday">Aujourd\'hui</button>':''}<button class="btn small" id="dnext" ${next?'':'disabled'}>${next?short(next):''} ›</button></div>
  </div>
  <div class="tl"><section class="card tlcard"><div class="tlhd"><h3>Ligne du temps</h3><span class="note">Qui est présent, heure par heure</span></div>
    <div class="tlhead"><span></span><div class="tlticks">${ticks}</div></div>
    <div class="tlbody">${rowsH}${now}</div></section>
    <aside class="tlside">${cover}${todo}</aside></div>`;
  $('#main').innerHTML=h;
  bindViewSeg();if(S.mode==='draft')bindDraftBanner();
  const go=x=>{S.pday=x;render()};
  $('#dprev').onclick=()=>prev&&go(prev);$('#dnext').onclick=()=>next&&go(next);
  const dt=$('#dtoday');if(dt)dt.onclick=()=>go(today);
  document.querySelectorAll('.tbar[data-p]').forEach(b=>b.onclick=()=>{if(S.canEdit||noteOf(b.dataset.p,b.dataset.d))openSheet(b.dataset.p,b.dataset.d)});
  const f=id=>(S._todo||[]).find(x=>x.id===id);
  document.querySelectorAll('[data-tok]').forEach(b=>b.onclick=()=>acceptReq(f(b.dataset.tok)));
  document.querySelectorAll('[data-tno]').forEach(b=>b.onclick=()=>refuseReq(f(b.dataset.tno)));
  document.querySelectorAll('[data-tpv]').forEach(b=>b.onclick=()=>previewReq(f(b.dataset.tpv)));
  const ta=$('#tall');if(ta)ta.onclick=()=>{S.view='req';render()};
}
// ---------- compteurs ----------
function countFor(id,a,b){
  const o={TOT:0,ADM:0,MT:0,PERM:0,shifts:0,V:0,W:0,RECUP:0,O:0,CM:0,D:0,DP:0,MAL:0,FORM:0,WE:0};
  for(const d of daysBetween(a,b)){const c=codeOf(id,d);
    if(WORK.includes(c)){o[c]++;o.shifts++;if(dow(d)===5)o.WE++}
    if(['V','W','WO','RECUP','O','CM','D','DP','MAL','FORM'].includes(c))o[c]++;
  }
  return o;
}
function rangeOf(sel){
  const cfg=S.cfg;if(sel==='all')return [cfg.start,cfg.end];
  let a=sel+'-01',b=lastDay(sel);if(a<cfg.start)a=cfg.start;if(b>cfg.end)b=cfg.end;return [a,b];
}
function renderStats(){
  const months=monthsList();const t=todayStr().slice(0,7);
  if(!S.statRange||(S.statRange!=='all'&&!months.includes(S.statRange)))S.statRange=months.includes(t)?t:'all';
  const [a,b]=rangeOf(S.statRange);
  const rows=allRows().map(r=>({r,o:countFor(r.id,a,b)}));
  const cols=[['TOT','TOT'],['ADM','ADM'],['MT','MT'],['PERM','PERM']];
  const LV=['V','W','WO','RECUP','O','CM','D','DP','MAL','FORM'].filter(k=>['V','W','RECUP'].includes(k)||rows.some(x=>x.o[k]));
  let h=`<section class="panel">
    <div class="bar" style="justify-content:space-between"><h3>Compteurs</h3>
    <select id="rng" aria-label="Période"><option value="all" ${S.statRange==='all'?'selected':''}>Toute la période</option>${months.map(m=>`<option value="${m}" ${S.statRange===m?'selected':''}>${monthLabel(m)}</option>`).join('')}</select></div>
    <p>Nombre de shifts et de jours de congé de chacun, du ${fmtDay(a)} au ${fmtDay(b)} ${b.slice(0,4)}.</p>
    <div class="scroll"><table class="stats simple"><thead>
      <tr><th rowspan="2"></th><th colspan="6" class="grp">Shifts</th><th colspan="${LV.length}" class="grp">Congés et absences (jours)</th></tr>
      <tr>${cols.map(([k,l])=>`<th><span class="chip ${kClass(k)}">${l}</span></th>`).join('')}<th>Total</th><th title="Week-ends travaillés (WE ADM ou WE PERM)">WE</th>${LV.map(k=>`<th title="${esc(codeLabel(k))}"><span class="chip ${kClass(k)}">${esc(chipText(k))}</span></th>`).join('')}</tr></thead><tbody>
    ${rows.map(({r,o})=>`<tr class="${r.dir?'dir':''}"><td>${esc(r.name)}</td>${cols.map(([k])=>`<td>${o[k]||'<span class="z">0</span>'}</td>`).join('')}<td class="tot">${o.shifts}</td><td>${o.WE||'<span class="z">0</span>'}</td>${LV.map(k=>`<td>${o[k]||'<span class="z">0</span>'}</td>`).join('')}</tr>`).join('')}
    </tbody></table></div>
    <p class="note">WE : nombre de week-ends travaillés (les PERM et ADM du week-end restent aussi comptés dans leur colonne). V vacances · W wish (non confirmées) · R récup · O funérailles · CM congé maternité · D déménagement · DP déplacement (affichés dès qu'il y en a). Les week-ends et fériés ne sont pas comptés dans les congés.</p>
  </section>`;
  if(S.canEdit&&typeof recupTableHtml==='function'){S.panels=S.panels||{};if(S.panels.recups===undefined)S.panels.recups=true;h+=recupTableHtml()}
  $('#main').innerHTML=h;
  $('#rng').onchange=e=>{S.statRange=e.target.value;render()};
  if(S.canEdit&&typeof bindRecups==='function')bindRecups();
}


// ---------- fenêtre d'édition d'une case ----------
function closeSheet(){$('#modal').hidden=true;$('#modal').innerHTML=''}
function openSheet(p,d,days){
  days=days&&days.length>1?days:null;
  const m=$('#modal');const r=allRows().find(x=>x.id===p);const cur=days?(days.every(x=>(codeOf(p,x)||'R')===(codeOf(p,days[0])||'R'))?(codeOf(p,days[0])||'R'):''):(codeOf(p,d)||'R');const nt=noteOf(p,d);
  const sh=shifts();const we=dow(d)>4;
  const head=`<div><h3>${esc(r.name)}</h3><div class="sub">${days?rangeLabel(days):DAYN[dow(d)]+' '+fmtDay(d)+' '+d.slice(0,4)+(holiday(d)?' · '+esc(holiday(d).label):'')}</div></div>`;
  if(!S.canEdit){
    m.innerHTML=`<div class="sheet" role="dialog" aria-modal="true">${head}<div><span class="chip ${kClass(cur)}">${esc(chipText(cur))}</span> ${esc(codeLabel(cur))}</div>${nt?`<div class="summary">${esc(nt)}</div>`:''}<div class="row"><button class="btn" data-x="close">Fermer</button></div></div>`;
  }else{
    const extra=Object.keys(sh).filter(k=>!CODES.includes(k));
    const opts=[...WORK,...extra,'R','V','W','WO','RECUP','F','MAL','FORM','O','CM','D','DP'];
    const sub=c=>sh[c]?(we&&sh[c].we?sh[c].we:sh[c].wk).replace(/ \+ nuit.*/,' + nuit'):({R:'Repos',V:'Vacances',W:'Wish',RECUP:'Récup',F:'Férié',MAL:'Maladie',FORM:'Formation',O:'Funérailles',CM:'Congé mat.',D:'Déménag.',DP:'Déplacement'}[c]||c);
    m.innerHTML=`<div class="sheet" role="dialog" aria-modal="true">${head}
      <div class="opts">${opts.map(c=>`<button class="opt ${kClass(c)} ${c===cur?'cur':''}" data-c="${c}" aria-pressed="${c===cur}">${esc(chipText(c))}<small>${esc(sub(c))}</small></button>`).join('')}</div>
      <div><label for="note-in">Note${days?' (sur le '+fmtDay(d)+')':''}${cur==='RECUP'?' (jour récupéré)':''}</label><textarea id="note-in" rows="2" placeholder="Ex. récup du samedi 7 nov., à sa demande…">${esc(nt)}</textarea></div>
      <div class="row"><button class="btn ghost" data-x="auto">Revenir à la rotation</button><span style="flex:1"></span><button class="btn" data-x="close">Annuler</button><button class="btn primary" data-x="save">Enregistrer</button></div></div>`;
    let sel=cur;
    m.querySelectorAll('.opt').forEach(b=>b.onclick=()=>{sel=b.dataset.c;m.querySelectorAll('.opt').forEach(x=>{x.classList.toggle('cur',x===b);x.setAttribute('aria-pressed',x===b)})});
    m.querySelector('[data-x="save"]').onclick=async()=>{
      const nv=$('#note-in').value.trim();closeSheet();
      if(nv!==nt)await saveNote(p,d,nv);
      if(sel&&sel!==cur)await applyCode(p,days||[d],sel);
      toast('Enregistré');
    };
    m.querySelector('[data-x="auto"]').onclick=async()=>{closeSheet();const patch={};(days||[d]).forEach(x=>patch[x]=r.dir?(dow(x)<5?'ADM':'R'):autoCode(p,x));await saveCells({[p]:patch});toast('Remis selon la rotation')};
  }
  m.querySelectorAll('[data-x="close"]').forEach(b=>b.onclick=closeSheet);
  m.hidden=false;(m.querySelector('.opt.cur')||m.querySelector('button')).focus();
}
$('#modal').addEventListener('click',e=>{if(e.target.id==='modal')closeSheet()});

// ---------- roue crantée : choix rapide du shift ----------
const WHEEL=['TOT','ADM','MT','PERM','R','V','W','WO','RECUP'];
function gearSvg(){const n=9,ro=18,ri=14,st=2*Math.PI/n,pt=(r,t)=>(20+r*Math.cos(t)).toFixed(2)+','+(20+r*Math.sin(t)).toFixed(2);let p=[];
  for(let k=0;k<n;k++){const t=k*st;p.push(pt(ri,t-st*.32),pt(ro,t-st*.18),pt(ro,t+st*.18),pt(ri,t+st*.32))}
  return `<svg viewBox="0 0 40 40" width="34" height="34" aria-hidden="true"><polygon points="${p.join(' ')}" fill="currentColor"/><circle cx="20" cy="20" r="6.5" fill="var(--accent-soft)"/></svg>`}
function closeWheel(){document.querySelectorAll('td.selr').forEach(t=>t.classList.remove('selr'));const w=$('#wheel');if(!w)return;w.classList.remove('open');setTimeout(()=>w.remove(),180)}
function rangeLabel(days){return days.length+' jours · '+DAYN[dow(days[0])]+' '+fmtDay(days[0])+' → '+DAYN[dow(days[days.length-1])]+' '+fmtDay(days[days.length-1])}
// Applique un code à plusieurs jours : les absences ne sont posées que du lundi au vendredi hors fériés.
async function applyCode(p,days,c){
  if(c==='DEL'){const patch={};days.forEach(x=>patch[x]='');await saveCells({[p]:patch});return days.length}
  let ds=days;if(LEAVE.includes(c)&&c!=='F'&&c!=='WO'){const wk=days.filter(x=>dow(x)<5&&!holiday(x));if(wk.length)ds=wk}
  const patch={};ds.forEach(x=>patch[x]=LEAVE.includes(c)?c:c+'*');await saveCells({[p]:patch});return ds.length;
}
function openWheel(btn,days,kb){
  if($('#wheel'))$('#wheel').remove();days=days&&days.length>1?days:null;const p=btn.dataset.p,d=btn.dataset.d;const r=allRows().find(x=>x.id===p);
  const cur=days?(days.every(x=>(codeOf(p,x)||'R')===(codeOf(p,days[0])||'R'))?(codeOf(p,days[0])||'R'):''):(codeOf(p,d)||'R');
  const rc=btn.getBoundingClientRect();const R=78,pad=R+30;
  const cx=Math.max(pad,Math.min(innerWidth-pad,rc.left+rc.width/2)),cy=Math.max(pad,Math.min(innerHeight-pad,rc.top+rc.height/2));
  const sh=shifts();const extra=Object.keys(sh).filter(k=>!WHEEL.includes(k)&&!CODES.includes(k));const items=[...WHEEL,...extra,'DEL'];
  const w=document.createElement('div');w.id='wheel';w.className='wheel';w.setAttribute('role','dialog');w.setAttribute('aria-label','Choisir le shift de '+r.name+' le '+fmtDay(d));
  w.innerHTML=`<div class="wscrim"></div><div class="wring" style="left:${cx}px;top:${cy}px">
    <div class="wdisc"></div>
    <div class="wlabel">${esc(r.name)}<br><span>${days?days.length+' jours':DAYN[dow(d)]+' '+fmtDay(d)}</span></div>
    ${items.map((c,i)=>{const ang=-Math.PI/2+i*2*Math.PI/items.length;return `<button class="witem ${c==='DEL'?'k-del':kClass(c)} ${c===cur?'cur':''}" data-c="${c}" style="--x:${(R*Math.cos(ang)).toFixed(1)}px;--y:${(R*Math.sin(ang)).toFixed(1)}px;--i:${i}" title="${c==='DEL'?'Effacer la case':esc(codeLabel(c))}" aria-label="${c==='DEL'?'Effacer la case':esc(codeLabel(c))}">${c==='DEL'?'✕':esc(chipText(c))}</button>`}).join('')}
    <button class="wgear" title="Plus d'options et note" aria-label="Plus d'options et note">${gearSvg()}</button></div>`;
  document.body.appendChild(w);requestAnimationFrame(()=>requestAnimationFrame(()=>w.classList.add('open')));
  w.querySelector('.wscrim').onclick=closeWheel;
  w.querySelector('.wgear').onclick=()=>{closeWheel();openSheet(p,days?days[0]:d,days)};
  w.querySelectorAll('.witem').forEach(b=>b.onclick=async()=>{const c=b.dataset.c;b.classList.add('pick');setTimeout(closeWheel,140);if(c!==cur){const n=await applyCode(p,days||[d],c);toast(r.name+' · '+(days?n+' jour(s)':fmtDay(d))+' : '+(c==='DEL'?'case effacée':codeLabel(c)))}});
  if(kb)(w.querySelector('.witem.cur')||w.querySelector('.witem')).focus();
}
document.addEventListener('keydown',e=>{if(e.key==='Escape')closeWheel()});

// ---------- info-bulle des notes ----------
function hideTip(){const t=$('#tip');if(t)t.hidden=true}
document.addEventListener('mouseover',e=>{const el=e.target.closest&&e.target.closest('[data-note]');const t=$('#tip');if(!t)return;
  if(!el||S.drag){t.hidden=true;return}
  t.textContent=el.dataset.note;t.hidden=false;const rc=el.getBoundingClientRect();const w=t.offsetWidth,h=t.offsetHeight;
  t.style.left=Math.max(8,Math.min(innerWidth-w-8,rc.left+rc.width/2-w/2))+'px';t.style.top=(rc.top-h-8>8?rc.top-h-8:rc.bottom+8)+'px'});
addEventListener('scroll',hideTip,{passive:true});

// ---------- sélection de plusieurs jours à la souris (une seule personne) ----------
function paintSel(){document.querySelectorAll('td.selr').forEach(t=>t.classList.remove('selr'));const g=S.drag;if(!g)return;
  const [a,b]=[g.d0,g.d1].sort();document.querySelectorAll(`button.cell[data-p="${g.p}"]`).forEach(x=>{if(x.dataset.d>=a&&x.dataset.d<=b&&x.offsetParent)x.parentElement.classList.add('selr')})}
document.addEventListener('pointerdown',e=>{if(!S.canEdit||e.pointerType!=='mouse'||e.button!==0)return;const c=e.target.closest&&e.target.closest('button.cell');if(!c||!c.closest('#main'))return;
  e.preventDefault();S.drag={p:c.dataset.p,d0:c.dataset.d,d1:c.dataset.d,moved:false};hideTip()});
document.addEventListener('pointermove',e=>{const g=S.drag;if(!g)return;const el=document.elementFromPoint(e.clientX,e.clientY);const c=el&&el.closest&&el.closest('button.cell');
  if(c&&c.dataset.p===g.p&&c.dataset.d!==g.d1){g.d1=c.dataset.d;g.moved=true;paintSel()}});
document.addEventListener('pointerup',e=>{const g=S.drag;if(!g)return;S.drag=null;
  if(!g.moved||g.d0===g.d1){document.querySelectorAll('td.selr').forEach(t=>t.classList.remove('selr'));const c=e.target.closest&&e.target.closest('button.cell');if(c&&c.dataset.p===g.p&&c.dataset.d===g.d0&&!$('#wheel'))openWheel(c);S.skipClick=true;setTimeout(()=>S.skipClick=false,50);return}
  S.skipClick=true;setTimeout(()=>S.skipClick=false,50);
  const [a,b]=[g.d0,g.d1].sort();const days=daysBetween(a,b).filter(x=>x>=S.cfg.start&&x<=S.cfg.end);
  const anchor=document.querySelector(`button.cell[data-p="${g.p}"][data-d="${g.d1}"]`);S.drag={p:g.p,d0:g.d0,d1:g.d1};paintSel();S.drag=null;
  if(anchor)openWheel(anchor,days)});
document.addEventListener('keydown',e=>{if(e.key==='Escape'&&!$('#modal').hidden)closeSheet()});

// ---------- gestion ----------
S.ad={p:'',c:'V',a:'',b:'',only:true};S.sw={d:'',a:'',b:''};
function leaveRanges(fromDay){
  const cfg=S.cfg,out=[];
  for(const r of allRows()){let cur=null;for(const d of daysBetween(cfg.start,cfg.end)){const c=codeOf(r.id,d);
    if(LEAVE.includes(c)&&c!=='F'){if(cur&&cur.c===c&&dParse(d)-dParse(cur.last)<=3*864e5&&daysBetween(cur.last,d).slice(1,-1).every(x=>!WORK.includes(codeOf(r.id,x)))){cur.to=d;cur.last=d;cur.n++}else{cur={r,c,from:d,to:d,last:d,n:1};out.push(cur)}}}}
  return out.filter(x=>!fromDay||x.to>=fromDay).sort((x,y)=>x.from.localeCompare(y.from));
}
// Jours d'absence : du lundi au vendredi, hors fériés (les week-ends ne sont pas décomptés).
function absenceDays(a,b){return daysBetween(a,b).filter(d=>d>=S.cfg.start&&d<=S.cfg.end&&dow(d)<5&&!holiday(d))}
async function createNextMonth(){
  const cfg=S.cfg;const nm=nextMonth(cfg.end.slice(0,7));const nc={...cfg,end:lastDay(nm)};
  if(S.mode==='draft'){const blank=[...(S.draft.blank||[]),nm];await saveDraft({...S.draft,end:nc.end,blank});S.month=nm;render();toast(monthLabel(nm)+' ajouté vierge : rentre les congés, wish et off, puis clique sur « Créer le planning ».');return}
  const next=generate(nc,S.cells,dAdd(cfg.end,1));await save('config',nc);await save('grid',{cells:next,notes:S.notes||{}});S.month=nm;render();toast(monthLabel(nm)+' préparé selon la rotation. Tu peux ajuster les cases.');
}
function restoreCode(p,d){const locked=S.cfg.locked&&d<=S.cfg.locked;const r=allRows().find(x=>x.id===p);if(r.dir||locked)return dow(d)<5?'ADM':'R';return autoCode(p,d)}
function renderAdmin(){
  const cfg=S.cfg,rows=allRows(),sh=shifts(),ad=S.ad,today=todayStr();
  if(!ad.a){ad.a=today>cfg.start?today:cfg.start;ad.b=ad.a}
  const typeName=Object.fromEntries(LEAVE_TYPES);
  const person=rows.find(r=>r.id===ad.p);
  const target=person&&ad.a&&ad.b&&ad.b>=ad.a?absenceDays(ad.a,ad.b):[];
  const allR=leaveRanges(today);const ranges=S.adf?allR.filter(x=>x.r.id===S.adf):allR;
  const nm=nextMonth(cfg.end.slice(0,7));
  const lockTxt=!cfg.locked?'':cfg.locked>=cfg.end?'Les mois existants sont fixés : ils ne changent que case par case.':`Jusqu'au ${fmtDay(cfg.locked)} ${cfg.locked.slice(0,4)}, le planning est fixé : il ne change que case par case.`;
  const swp=S.sw;const sa=rows.find(r=>r.id===swp.a),sb=rows.find(r=>r.id===swp.b);
  let h=`<div class="admin">
  <section class="panel"><h3>Poser une absence</h3>
    <div class="step"><span>1 · Qui</span><div class="pgrid compact">${rows.map(r=>personCard(r,`data-ap="${esc(r.id)}"`,ad.p===r.id,'')).join('')}</div></div>
    <div class="step"><span>2 · Quoi</span><div class="tiles">${LEAVE_TYPES.map(([c,l])=>`<button type="button" class="tile2" data-ac="${c}" aria-pressed="${ad.c===c}"><span class="chip ${kClass(c)}">${esc(chipText(c))}</span><span>${l}</span></button>`).join('')}</div></div>
    <div class="step"><span>3 · Quand</span><div class="dates"><label>Du<button type="button" class="dp" id="ad-a" value="${ad.a}" min="${cfg.start}" max="${cfg.end}" data-mark="${esc(ad.p)}"></button></label><label>Au<button type="button" class="dp" id="ad-b" value="${ad.b}" min="${ad.a||cfg.start}" max="${cfg.end}" data-rf="${ad.a}" data-mark="${esc(ad.p)}"></button></label></div></div>
    ${person&&target.length?`<div class="summary"><b>${esc(person.name)}</b> : ${typeName[ad.c]} du ${fmtDay(ad.a)} au ${fmtDay(ad.b)}, soit <b>${target.length} jour${target.length>1?'s':''}</b> (week-ends et fériés non comptés).</div>`:''}
    <div class="bar"><button class="btn primary" id="ad-go" ${target.length?'':'disabled'}>Poser l'absence</button></div>
  </section>

  <section class="panel"><div class="bar" style="justify-content:space-between"><h3>Absences à venir</h3>
    <select id="adf" aria-label="Filtrer les absences"><option value="">Toute l'équipe</option>${rows.map(r=>`<option value="${esc(r.id)}" ${S.adf===r.id?'selected':''}>${esc(r.name)}</option>`).join('')}</select></div>
    ${ranges.length?`<div class="list">${ranges.map((x,i)=>`<div class="it"><span class="chip ${kClass(x.c)}">${esc(chipText(x.c))}</span><span class="who">${esc(x.r.name)}</span><span class="when">${fmtDay(x.from)}${x.to!==x.from?' → '+fmtDay(x.to):''} · ${x.n} j</span>
      ${x.c==='W'?`<button class="btn small" data-conf="${i}">Confirmer</button>`:''}<button class="btn small ghost" data-del="${i}" aria-label="Retirer">Retirer</button></div>`).join('')}</div>`:'<p>Aucune absence à venir.</p>'}
    <p class="note">« Confirmer » transforme une wish en vacances. Après un retrait, recalcule la période si besoin.</p>
  </section>

  <section class="panel"><h3>Échanger deux personnes</h3>
    <p>Les deux personnes échangent leur shift sur la journée choisie.</p>
    <div class="dates"><label>Jour<button type="button" class="dp" id="sw-d" value="${swp.d}" min="${cfg.start}" max="${cfg.end}"></button></label>
      <label>Personne 1<select id="sw-a"><option value="">Choisir</option>${rows.map(r=>`<option value="${esc(r.id)}" ${swp.a===r.id?'selected':''}>${esc(r.name)}</option>`).join('')}</select></label>
      <label>Personne 2<select id="sw-b"><option value="">Choisir</option>${rows.map(r=>`<option value="${esc(r.id)}" ${swp.b===r.id?'selected':''}>${esc(r.name)}</option>`).join('')}</select></label></div>
    ${sa&&sb&&swp.d&&sa!==sb?`<div class="summary"><b>${esc(sa.name)}</b> <span class="chip ${kClass(codeOf(sa.id,swp.d)||'R')}">${esc(chipText(codeOf(sa.id,swp.d)||'R'))}</span> → <span class="chip ${kClass(codeOf(sb.id,swp.d)||'R')}">${esc(chipText(codeOf(sb.id,swp.d)||'R'))}</span> &nbsp;·&nbsp; <b>${esc(sb.name)}</b> <span class="chip ${kClass(codeOf(sb.id,swp.d)||'R')}">${esc(chipText(codeOf(sb.id,swp.d)||'R'))}</span> → <span class="chip ${kClass(codeOf(sa.id,swp.d)||'R')}">${esc(chipText(codeOf(sa.id,swp.d)||'R'))}</span></div>`:''}
    <div class="bar"><button class="btn primary" id="sw-go" ${sa&&sb&&swp.d&&sa!==sb?'':'disabled'}>Échanger</button></div>
  </section>

  ${recruitHtml()}
  ${accessPanelHtml()}
  <section class="panel" style="grid-column:1/-1"><h3>Réglages</h3>
    <details class="adv"><summary>Recalculer une période</summary>
      <p class="note" style="margin-top:8px">${esc(lockTxt)} Pour ajouter un mois, va sur le dernier mois du planning et utilise le bouton « Préparer ».</p>
      <div class="dates" style="margin-top:10px"><label>À partir du<button type="button" class="dp" id="rg-from" value="${cfg.locked&&cfg.locked>=cfg.end?'':dAdd(cfg.locked||cfg.start,1)}" min="${cfg.locked?dAdd(cfg.locked,1):cfg.start}" max="${cfg.end}"></button></label>
      <label>Cases modifiées à la main<select id="rg-keep"><option value="keep">Garder</option><option value="drop">Remplacer</option></select></label>
      <button class="btn" id="rg-go">Recalculer</button></div>
    </details>
    <details class="adv"><summary>Équipe</summary>
      <div class="kv" style="margin-top:10px">${cfg.people.map((p,i)=>`<label>Nom<input type="text" id="pn-${i}" value="${esc(p.name)}"></label>`).join('')}
      <label>Directeur<input type="text" id="pn-dir" value="${esc(cfg.director?cfg.director.name:'')}"></label></div>
      <div class="bar" style="margin-top:10px"><button class="btn" id="pp-save">Enregistrer l'équipe</button></div>
    </details>
    <details class="adv"><summary>Horaires des shifts</summary>
      <div style="display:flex;flex-direction:column;gap:6px;margin-top:10px">
      <div class="shiftrow h"><span>Code</span><span>Semaine</span><span>Week-end</span><span>Heures</span></div>
      ${Object.entries(sh).map(([k,v])=>`<div class="shiftrow"><span class="chip ${kClass(k)}">${esc(k)}</span><input id="sw-${k}x" value="${esc(v.wk)}" aria-label="${k} semaine"><input id="se-${k}" value="${esc(v.we)}" aria-label="${k} week-end" placeholder="—"><input id="sh-${k}" type="number" step="0.5" value="${v.h}" aria-label="${k} heures"></div>`).join('')}
      </div><div class="bar" style="margin-top:10px"><button class="btn" id="sh-save">Enregistrer les horaires</button></div>
    </details>
    <details class="adv"><summary>Jours fériés</summary>
      <div class="list" style="margin-top:6px">${(cfg.holidays||[]).map((x,i)=>`<div class="it"><span class="who">${fmtDay(x.d)} ${x.d.slice(0,4)}</span><span class="when">${esc(x.label)}</span><button class="btn small ghost" data-hdel="${i}">Retirer</button></div>`).join('')}</div>
      <div class="dates" style="margin-top:8px"><label>Date<button type="button" class="dp" id="ho-d" value=""></button></label><label>Nom<input type="text" id="ho-l" placeholder="Ex. Ascension"></label><button class="btn" id="ho-add">Ajouter</button></div>
    </details>
    <details class="adv"><summary>Ordre de rotation (avancé)</summary>
      <p class="note" style="margin-top:8px">Cycle de ${layoutOf(cfg).n} semaines : ${layoutOf(cfg).names.map(x=>x.replace('Semaine ','').replace('Week-end','WE').toLowerCase()).join(', ')}. Indique où se trouve chacun la semaine qui suit la fin du planning.</p>
      <div class="kv" style="margin-top:8px">${cfg.people.map((p,i)=>{const wk=mondayOf(dAdd(cfg.end,1));const cur=lineOf(cfg,p,wk);return `<label>${esc(p.name)}<select id="pp-${i}">${layoutOf(cfg).names.map((n,k)=>`<option value="${k}" ${cur===k?'selected':''}>${k+1}. ${n}</option>`).join('')}</select></label>`}).join('')}</div>
      <div class="bar" style="margin-top:10px"><button class="btn" id="rot-save">Enregistrer l'ordre</button></div>
    </details>
  </section>
  </div>`;
  $('#main').innerHTML=h;
  const re=()=>render();
  document.querySelectorAll('[data-ap]').forEach(b=>b.onclick=()=>{ad.p=b.dataset.ap;re()});
  document.querySelectorAll('[data-ac]').forEach(b=>b.onclick=()=>{ad.c=b.dataset.ac;re()});
  $('#ad-a').onchange=e=>{ad.a=e.target.value;if(!ad.b||ad.b<ad.a)ad.b=ad.a;re()};
  $('#ad-b').onchange=e=>{ad.b=e.target.value;re()};
  $('#adf').onchange=e=>{S.adf=e.target.value;re()};
  $('#ad-go').onclick=async()=>{const patch={};target.forEach(d=>patch[d]=ad.c);await saveCells({[ad.p]:patch});toast(target.length+' jour(s) posé(s) pour '+person.name)};
  document.querySelectorAll('[data-del]').forEach(b=>b.onclick=async()=>{const x=ranges[+b.dataset.del];const patch={};daysBetween(x.from,x.to).forEach(d=>{if(codeOf(x.r.id,d)===x.c)patch[d]=restoreCode(x.r.id,d)});await saveCells({[x.r.id]:patch});toast('Absence retirée pour '+x.r.name+'. Vérifie les shifts de ces jours.')});
  document.querySelectorAll('[data-conf]').forEach(b=>b.onclick=async()=>{const x=ranges[+b.dataset.conf];const patch={};daysBetween(x.from,x.to).forEach(d=>{if(codeOf(x.r.id,d)==='W')patch[d]='V'});await saveCells({[x.r.id]:patch});toast('Wish confirmée en vacances pour '+x.r.name)});
  $('#sw-d').onchange=e=>{swp.d=e.target.value;re()};$('#sw-a').onchange=e=>{swp.a=e.target.value;re()};$('#sw-b').onchange=e=>{swp.b=e.target.value;re()};
  $('#sw-go').onclick=async()=>{const va=((S.cells[sa.id]||{})[swp.d])||'R',vb=((S.cells[sb.id]||{})[swp.d])||'R';const m=v=>LEAVE.includes(rawCode(v))?rawCode(v):rawCode(v)+'*';await saveCells({[sa.id]:{[swp.d]:m(vb)},[sb.id]:{[swp.d]:m(va)}});toast('Échange enregistré');};
  $('#rg-go').onclick=async()=>{
    let from=$('#rg-from').value;if(!from){toast('Choisis une date');return}
    if(cfg.locked&&from<=cfg.locked){toast('Cette période est fixée : modifie-la case par case');return}
    let base=S.cells;if($('#rg-keep').value==='drop'){base=JSON.parse(JSON.stringify(S.cells));for(const id in base)for(const d in base[id])if(d>=from&&String(base[id][d]).endsWith('*'))base[id][d]=''}
    await save('grid',{cells:generate(cfg,base,from),notes:S.notes||{}});toast('Planning recalculé à partir du '+fmtDay(from));
  };
  bindRecruit();
  $('#pp-save').onclick=async()=>{const people=cfg.people.map((p,i)=>({...p,name:$('#pn-'+i).value.trim()||p.name}));const director=cfg.director?{...cfg.director,name:$('#pn-dir').value.trim()||cfg.director.name}:null;await save('config',{...cfg,people,director});toast('Équipe enregistrée')};
  $('#sh-save').onclick=async()=>{const out={};for(const [k,v] of Object.entries(sh)){const hv=Number($('#sh-'+k).value)||0;out[k]={...v,wk:$('#sw-'+k+'x').value,we:$('#se-'+k).value,h:hv,hwe:v.hwe&&v.h?v.hwe-v.h+hv:hv}}await save('config',{...cfg,shifts:out});toast('Horaires enregistrés')};
  document.querySelectorAll('[data-hdel]').forEach(b=>b.onclick=async()=>{const hol=(cfg.holidays||[]).filter((_,i)=>i!==+b.dataset.hdel);await save('config',{...cfg,holidays:hol});toast('Férié retiré')});
  $('#ho-add').onclick=async()=>{const d=$('#ho-d').value,l=$('#ho-l').value.trim()||'Férié';if(!d){toast('Choisis une date');return}const hol=[...(cfg.holidays||[]).filter(x=>x.d!==d),{d,label:l}].sort((a,b)=>a.d.localeCompare(b.d));await save('config',{...cfg,holidays:hol});toast('Férié ajouté')};
  $('#rot-save').onclick=async()=>{const wk=mondayOf(dAdd(cfg.end,1));const wi=weekIndex(rotBase(cfg),wk);const N=layoutOf(cfg).n;const people=cfg.people.map((p,i)=>({...p,pos:((Number($('#pp-'+i).value)-wi)%N+N)%N}));await save('config',{...cfg,people});toast('Ordre de rotation enregistré')};
  bindAccessPanel();
}
function autoCodeSafe(pid,d){return autoCode(pid,d)}
document.querySelectorAll('.tabs button').forEach(b=>b.onclick=()=>{S.view=b.dataset.v;location.hash=b.dataset.v;render();scrollTo(0,0)});
if(['planning','me','stats','req','admin'].includes(location.hash.slice(1)))S.view=location.hash.slice(1);


// ---------- nouvelle recrue : ajout d'une personne et adaptation du cycle ----------
S.rec=S.rec||{name:'',from:''};
// Lundi à partir duquel le nouveau cycle s'applique (jamais dans le passé, jamais dans la période fixée).
function recruitStart(from){let H=mondayOf(from);const t=todayStr(),c=S._cfg||S.cfg;
  if(H<=t)H=dAdd(mondayOf(t),7);if(c.locked&&H<=c.locked)H=mondayOf(dAdd(c.locked,7));return H}
// Construit la nouvelle configuration : chacun garde la même distance jusqu'à son prochain week-end,
// la nouvelle personne prend la semaine normale libérée juste après un week-end (ou la semaine de nuits).
function recruitPlan(cfg,cells,name,from){
  const H=recruitStart(from);
  const rot=cfg.people.filter(p=>!p.fixed);
  const oldLay=layoutOf(cfg),newLay=rotLayout(oldLay.n+1);
  const lineAt=planLines({...cfg,end:cfg.end>dAdd(H,6)?cfg.end:dAdd(H,6)},cells,H);
  const segs=(lay)=>[lay.normals.filter(i=>i<lay.weA),lay.normals.filter(i=>i>lay.weA&&i<lay.weP)];
  const os=segs(oldLay),ns=segs(newLay);const map={0:0};
  map[oldLay.weA]=newLay.weA;map[oldLay.weA+1]=newLay.weA+1;map[oldLay.weP]=newLay.weP;map[oldLay.weP+1]=newLay.weP+1;
  const free=[];
  os.forEach((o,si)=>{const nn=ns[si];const shift=nn.length-o.length;o.forEach((ln,i)=>map[ln]=nn[i+shift]);for(let i=0;i<shift;i++)free.push(nn[i])});
  // Ligne actuelle de chacun, lue dans le planning réel (dernière semaine de nuits ou dernier week-end).
  const N=oldLay.n;
  const kind=(pid,w)=>{const c=d=>rawCode((cells[pid]||{})[dAdd(w,d)]);
    if(c(5)==='PERM'||c(6)==='PERM')return oldLay.weP;
    if(c(5)==='ADM'&&c(6)==='ADM')return oldLay.weA;
    if([0,1,2,3].filter(i=>c(i)==='PERM').length>=2)return 0;return -1};
  const cur={};
  for(const p of rot){let ln=-1;for(let j=1;j<=N+2&&ln<0;j++){const k=kind(p.id,dAdd(H,-7*j));if(k>=0)ln=(k+j)%N}
    cur[p.id]=ln>=0?ln:lineAt(p.id,H)}
  // Une ligne par personne : en cas de doublon, la personne passe sur la semaine normale libre la plus proche.
  const want=rot.map(p=>({p,l:map[cur[p.id]]}));const taken=new Set(),pos={};
  for(const x of want)if(!taken.has(x.l)){taken.add(x.l);pos[x.p.id]=x.l}
  for(const x of want)if(pos[x.p.id]===undefined){const c=newLay.normals.filter(l=>!taken.has(l)).sort((a,b)=>Math.abs(a-x.l)-Math.abs(b-x.l))[0];taken.add(c);pos[x.p.id]=c}
  const slot=free.find(x=>!taken.has(x))??newLay.normals.find(x=>!taken.has(x))??[...Array(newLay.n).keys()].find(x=>!taken.has(x));
  const maxId=Math.max(0,...cfg.people.map(p=>Number(String(p.id).replace(/\D/g,''))||0));
  const np={id:'p'+(maxId+1),name,pos:slot,from};
  const people=cfg.people.map(p=>p.fixed?p:{...p,pos:pos[p.id]});
  return {cfg:{...cfg,people:[...people,np],rotN:newLay.n,rotStart:H},H,np,n:newLay.n};
}
function recruitHtml(){
  const r=S.rec,cfg=S._cfg||S.cfg;const n=layoutOf(cfg).n;const t=todayStr();
  if(!r.from)r.from=dAdd(mondayOf(t),14);
  const H=recruitStart(r.from);
  return `<section class="panel"><h3>Nouvelle recrue</h3>
    <p>Ajoute une personne au planning. Le cycle de rotation passe de ${n} à ${n+1} semaines et le planning est recalculé à partir du ${DAYN[0]}. ${fmtDay(H)} ${H.slice(0,4)}.</p>
    <div class="dates"><label>Prénom<input type="text" id="rc-n" value="${esc(r.name)}" placeholder="Ex. Julie"></label>
      <label>Arrivée le<button type="button" class="dp" id="rc-d" value="${r.from}" min="${t}"></button></label></div>
    <div class="summary">Les week-ends de chacun restent aux mêmes dates jusqu'au recalcul, puis tombent environ toutes les ${String((n+1)/2).replace('.',',')} semaines au lieu de ${String(n/2).replace('.',',')}. Les congés, wish et cases modifiées à la main sont gardés.${S.draft?' Le prévisionnel est mis à jour aussi.':''}</div>
    <div class="bar"><button class="btn primary" id="rc-go" ${r.name.trim()?'':'disabled'}>Ajouter au planning</button></div>
    ${typeof accessPanelHtml==='function'?'<p class="note">Pense ensuite à indiquer son e-mail dans « Accès de l\'équipe » pour qu\'elle puisse se connecter.</p>':''}</section>`;
}
function bindRecruit(){
  const r=S.rec;
  $('#rc-n').oninput=e=>{r.name=e.target.value;$('#rc-go').disabled=!r.name.trim()};
  $('#rc-d').onchange=e=>{r.from=e.target.value;render()};
  $('#rc-go').onclick=()=>{const name=r.name.trim();if(!name)return;
    if(allRows().some(x=>x.name.toLowerCase()===name.toLowerCase())){toast(name+' est déjà dans le planning');return}
    const H=recruitStart(r.from);
    confirmBox('Ajouter '+name+' ?',`${name} apparaîtra dans le planning à partir du ${fmtDay(r.from)}. Les shifts de toute l'équipe seront recalculés à partir du lundi ${fmtDay(H)} (congés et cases modifiées à la main gardés).`,'Ajouter',()=>addPerson(name,r.from))};
}
async function addPerson(name,from){
  const mode=S.mode;S.mode='';
  const live=S._cfg;const plan=recruitPlan(live,S._cells||{},name,from);
  const nc={...plan.cfg,end:live.end};
  const cells=generate(nc,S._cells||{},plan.H<=nc.end?plan.H:dAdd(nc.end,1));
  // Entre son arrivée et le début du nouveau cycle (période déjà fixée) : ADM en semaine, repos le week-end.
  const fill=c=>{c[plan.np.id]=c[plan.np.id]||{};for(const d of daysBetween(from,dAdd(plan.H,-1)))if(d<=nc.end&&!c[plan.np.id][d])c[plan.np.id][d]=dow(d)<5&&!holiday(d)?'ADM':'R'};fill(cells);
  await save('config',nc);await save('grid',{cells,notes:S._notes||{}});
  if(S.draft){const dEnd=S.draft.end&&S.draft.end>nc.end?S.draft.end:nc.end;const dc=generate({...nc,end:dEnd},S.draft.cells||{},plan.H);fill(dc);
    const bc=JSON.parse(JSON.stringify((S.draft.base||{}).cells||{}));for(const pid in cells)for(const d in cells[pid])if(d>=plan.H){bc[pid]=bc[pid]||{};bc[pid][d]=cells[pid][d]}
    await saveDraft({...S.draft,cells:dc,base:{...(S.draft.base||{}),cells:bc}})}
  S.mode=mode;S.rec={name:'',from:''};
  toast(name+' ajouté(e) : cycle de '+plan.n+' semaines à partir du '+fmtDay(plan.H));
}

// ---------- mon espace (chaque personne) ----------
const REQ_TYPES=[['V','Congés'],['RECUP','Récup'],['W','Wish'],['WO','Wish off'],['R','Off']];
const REQ_LABEL={V:'Congés',RECUP:'Récup',W:'Wish',WO:'Wish off',R:'Off'};
S.rq={c:'V',a:'',b:'',msg:''};
function managerName(){return (S.cfg&&S.cfg.managerName)||'Laurent'}
function decisionOf(rid){return (S.decisions||{})[rid]||null}
function statusHtml(rid){const d=decisionOf(rid);
  if(!d)return '<span class="st wait">En attente</span>';
  const at=d.at?`<div class="stamp">${d.status==='ok'?'acceptée':'refusée'} le ${fmtStamp(d.at)}</div>`:'';
  return d.status==='ok'?'<span class="st ok">Acceptée</span>'+at:`<span class="st no">Refusée</span>${at}${d.comment?`<div class="note">${esc(d.comment)}</div>`:''}`}
function myPid(){if(S.myPid)return S.myPid;if(S.canEdit){const g=guessPerson(lsGet('prenom'));return g?g.id:''}return ''}
async function saveMine(data){
  if(!S.db||!S.uid){toast('Connecte-toi pour utiliser ton espace');return false}
  const me=allRows().find(r=>r.id===myPid());data={...data,pid:myPid(),email:S.email,name:me?me.name:lsGet('prenom')};
  try{S.mine=data;render();await S.db.doc('requests/'+S.uid).set(data);return true}
  catch(e){console.error(e);toast(e&&e.code==='permission-denied'?'Ton accès n\'est pas encore validé par le manager.':'Échec de l\'envoi, réessaie');return false}
}
function nextShiftInfo(pid){
  const cfg=S.cfg;let d=todayStr();if(d<cfg.start)d=cfg.start;
  for(let i=0;i<60&&d<=cfg.end;i++){const c=codeOf(pid,d);if(WORK.includes(c))return {d,c};d=dAdd(d,1)}
  return null;
}
function dayLabel(d){const today=todayStr();if(d===today)return "Aujourd'hui";if(d===dAdd(today,1))return 'Demain';return DAYN[dow(d)]+' '+fmtDay(d)}
const AICONS={leave:'M3 5h18v16H3zM3 10h18M8 3v4M16 3v4',xch:'M7 7h13l-3-3M17 17H4l3 3',cal:'M3 4.5h18v17H3zM3 9.5h18M8 2.5v4M16 2.5v4'};
function heroHtml(pid){
  const ns=nextShiftInfo(pid);
  if(!ns)return `<section class="hero off"><div class="hi"><span class="lbl">Prochain shift</span><h2 class="time">Rien de prévu</h2><span class="sub">Aucun shift à venir dans le planning actuel.</span></div></section>`;
  const sh=shifts()[ns.c]||{};const txt=(dow(ns.d)>4&&sh.we?sh.we:sh.wk)||'';const night=/nuit/i.test(txt);
  const hrs=txt.replace(/ \+ nuit.*/,'');
  return `<section class="hero"><div class="hi"><span class="lbl">${dayLabel(ns.d)===("Aujourd'hui")?'Ton shift du jour':'Ton prochain shift'}</span>
    <h2 class="time">${esc(dayLabel(ns.d))}${hrs?', '+esc(hrs):''}</h2>
    <span class="sub">${esc(codeLabel(ns.c))}${night&&!/nuit/i.test(codeLabel(ns.c))?' · nuit de permanence jusqu\'à 06:00':''}</span></div>
    <div class="badge2"><b>${esc(chipText(ns.c))}</b><span>${esc(codeLabel(ns.c))}</span></div></section>`;
}
function renderMe(){
  const cfg=S.cfg;const rows=allRows();
  if(!S.uid){$('#main').innerHTML='<div class="empty">Connecte-toi pour accéder à ton espace.</div>';return}
  if(!S.mineLoaded){$('#main').innerHTML='<div class="empty">Chargement de ton espace…</div>';return}
  const pid=myPid();const me=rows.find(r=>r.id===pid);
  if(!me){
    $('#main').innerHTML=`<section class="panel login"><h3>Profil non relié</h3><p>Ton e-mail n'est relié à aucune personne du planning. Dans Gestion › Accès de l'équipe, indique ton e-mail sur ta ligne.</p></section>`;
    return;
  }
  // mois affiché
  const months=monthsList();if(!S.month||!months.includes(S.month)){const t=todayStr().slice(0,7);S.month=months.includes(t)?t:months[0]}
  const mi=months.indexOf(S.month);const [y,mm]=S.month.split('-').map(Number);
  const [a,b]=rangeOf(S.month);const o=countFor(pid,a,b);const today=todayStr();
  const sh=shifts();
  const first=S.month+'-01';const lead=dow(first);const nd=Number(lastDay(S.month).slice(8));
  let cal='';for(let i=0;i<lead;i++)cal+='<div class="mdot off"></div>';
  for(let k=1;k<=nd;k++){const d=S.month+'-'+String(k).padStart(2,'0');const inR=d>=cfg.start&&d<=cfg.end;const c=inR?(codeOf(pid,d)||'R'):'';const nt=noteOf(pid,d);
    const off=!inR||(c==='R'&&dow(d)>4);
    cal+=`<div class="mdot ${off?'off':kClass(c)} ${dow(d)>4?'we':''} ${d===today?'today':''}" title="${esc(fmtDay(d))} : ${esc(off?'Repos':codeLabel(c))}${nt?' — '+esc(nt):''}">
      <span class="n">${k}</span>${off?'':esc(chipText(c))}</div>`}
  // compteurs vs moyenne de l'équipe
  const teamRows=rows.filter(r=>!r.dir);
  const avgOf=k=>teamRows.length?teamRows.reduce((s,r)=>s+countFor(r.id,a,b)[k],0)/teamRows.length:0;
  const cmpKeys=[['TOT','TOT'],['ADM','ADM'],['MT','MT'],['PERM','PERM']];
  const maxV=Math.max(1,...cmpKeys.map(([k])=>Math.max(o[k],avgOf(k))));
  const rq=S.rq;if(!rq.a){rq.a=today>cfg.start?today:cfg.start;rq.b=rq.a}
  const nDays=rq.a&&rq.b&&rq.b>=rq.a?daysBetween(rq.a,rq.b).filter(d=>rq.c==='R'||rq.c==='WO'||(dow(d)<5&&!holiday(d))).length:0;
  const items=((S.mine&&S.mine.items)||[]).slice().sort((x,z)=>z.created.localeCompare(x.created));
  const pend=items.filter(x=>!decisionOf(x.id)).length;
  const tab=S.meTab||'plan';
  const tabs=[['plan','Tableau de bord'],['list','Mes demandes'+(pend?` <span class="badge">${pend}</span>`:'')]];
  const aic=(k,c)=>`<span class="aic" style="background:${c}"><svg viewBox="0 0 24 24" width="20" height="20" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="${AICONS[k]}"></path></svg></span>`;
  let body='';
  if(tab==='plan')body=`${heroHtml(pid)}
  <div class="actions3">
    <button type="button" class="atile" data-mt="leave">${aic('leave','var(--accent)')}<b>Demander des congés</b></button>
    <button type="button" class="atile" data-mt="xch">${aic('xch','var(--hero-bg-2)')}<b>Échanger un shift</b></button>
    <button type="button" class="atile" id="me-ics">${aic('cal','#16316a')}<b>Ajouter à mon calendrier</b></button>
  </div>
  <section class="panel mecal">
    <div class="calhead"><div class="monthnav sm"><button class="iconbtn" id="mprev" aria-label="Mois précédent" ${mi<=0?'disabled':''}>‹</button><h3>${MN[mm-1]} <span>${y}</span></h3><button class="iconbtn" id="mnext" aria-label="Mois suivant" ${mi>=months.length-1?'disabled':''}>›</button></div></div>
    <div class="mcal"><div class="mch">Lun</div><div class="mch">Mar</div><div class="mch">Mer</div><div class="mch">Jeu</div><div class="mch">Ven</div><div class="mch we">Sam</div><div class="mch we">Dim</div>${cal}</div>
  </section>`;
  if(tab==='leave')body=`<section class="panel narrow"><button type="button" class="btn ghost small" data-mt="plan">‹ Tableau de bord</button><h3>Demande de congés</h3>
    <div class="step"><span>Type</span><div class="tiles">${REQ_TYPES.map(([c,l])=>`<button class="tile2" data-rc="${c}" aria-pressed="${rq.c===c}"><span class="chip ${kClass(c)}">${esc(chipText(c))}</span><span>${l}</span></button>`).join('')}</div></div>
    <div class="step"><span>Dates</span><div class="dates"><label>Du<button type="button" class="dp" id="rq-a" value="${rq.a}" data-mark="${esc(pid)}"></button></label><label>Au<button type="button" class="dp" id="rq-b" value="${rq.b}" min="${rq.a}" data-rf="${rq.a}" data-mark="${esc(pid)}"></button></label></div></div>
    <div class="step"><span>Message</span><textarea id="rq-m" rows="2" placeholder="${rq.c==='RECUP'?'Ex. récup du samedi 7 nov.':'Ex. mariage de ma sœur'}">${esc(rq.msg)}</textarea></div>
    ${nDays?`<div class="summary">${REQ_LABEL[rq.c]} du ${fmtDay(rq.a)} au ${fmtDay(rq.b)} : <b>${nDays} jour${nDays>1?'s':''}</b> (week-ends et fériés non comptés).</div>`:''}
    <div class="bar"><button class="btn primary" id="rq-go" ${nDays?'':'disabled'}>Envoyer la demande</button></div>
  </section>`;
  if(tab==='xch')body=`<button type="button" class="btn ghost small" data-mt="plan" style="margin-bottom:-6px">‹ Tableau de bord</button>${exchangeHtml(pid)}`;
  if(tab==='list')body=`<section class="panel"><h3>Mes demandes</h3>
    ${items.length?`<div class="list">${items.map(x=>`<div class="it req"><span class="chip ${x.type==='XCH'?'k-XCH':kClass(x.type)}">${x.type==='XCH'?'⇄':esc(chipText(x.type))}</span><div class="when">${reqLabel(x)}${x.msg?`<div class="note">${esc(x.msg)}</div>`:''}<div class="stamp">envoyée le ${fmtStamp(x.created)}</div></div><div class="stc">${statusHtml(x.id)}</div><button class="xdel" data-cancel="${esc(x.id)}" title="${decisionOf(x.id)?'Retirer de la liste':'Annuler la demande'}" aria-label="Supprimer">×</button></div>`).join('')}</div>`:'<p>Aucune demande envoyée.</p>'}
  </section>`;
  let h=`<div class="me-head"><span class="av big" style="--h:${hueOf(me.id)}">${esc(initials(me.name))}</span><div><h2>Bonjour ${esc(me.name)}</h2><span class="note">${esc(typeof titleOf==='function'?titleOf(me):'')}</span></div>${typeof pushBellHtml==='function'?pushBellHtml():''}</div>
  <nav class="segtabs metabs" aria-label="Mon espace">${tabs.map(([k,l])=>`<button data-mt="${k}" aria-pressed="${tab===k}">${l}</button>`).join('')}</nav>
  ${body}`;
  $('#main').innerHTML=h;
  const re=()=>render();
  document.querySelectorAll('[data-mt]').forEach(b=>b.onclick=()=>{S.meTab=b.dataset.mt;re()});
  if(typeof bindPushBell==='function')bindPushBell();
  if(tab==='plan'){$('#mprev').onclick=()=>{S.month=months[mi-1];re()};$('#mnext').onclick=()=>{S.month=months[mi+1];re()};$('#me-ics').onclick=()=>openExport(pid)}
  if(tab==='leave'){
    document.querySelectorAll('[data-rc]').forEach(b=>b.onclick=()=>{rq.msg=$('#rq-m').value;rq.c=b.dataset.rc;re()});
    $('#rq-a').onchange=e=>{rq.msg=$('#rq-m').value;rq.a=e.target.value;if(!rq.b||rq.b<rq.a)rq.b=rq.a;re()};
    $('#rq-b').onchange=e=>{rq.msg=$('#rq-m').value;rq.b=e.target.value;re()};
    $('#rq-m').oninput=e=>{rq.msg=e.target.value};
    $('#rq-go').onclick=async()=>{
      const it={id:'r'+Date.now().toString(36)+Math.random().toString(36).slice(2,6),type:rq.c,from:rq.a,to:rq.b,days:nDays,msg:$('#rq-m').value.trim(),created:new Date().toISOString()};
      if(await saveMine({...S.mine,items:[...((S.mine&&S.mine.items)||[]),it]})){rq.msg='';S.meTab='list';toast('Demande envoyée')}
    };
  }
  if(tab==='xch')bindExchange(pid);
  if(tab==='list')document.querySelectorAll('[data-cancel]').forEach(b=>b.onclick=async()=>{const was=decisionOf(b.dataset.cancel);if(await saveMine({...S.mine,items:S.mine.items.filter(x=>x.id!==b.dataset.cancel)}))toast(was?'Retirée de ta liste':'Demande annulée')});
}

// ---------- demandes reçues (manager) ----------
function pendingCount(){return (S.reqs||[]).reduce((n,r)=>n+(r.items||[]).filter(x=>!decisionOf(x.id)).length,0)}
function renderReq(){
  const rows=allRows();const all=[];
  for(const r of S.reqs||[]){const p=rows.find(x=>x.id===r.pid);for(const x of r.items||[])all.push({...x,uid:r.uid,pid:r.pid,pname:p?p.name:'Inconnu',acc:r.email})}
  const filt=S.rqf||'wait',kind=S.rqk||'leave';
  if(kind==='hist')return renderHist(all);
  const nk=k=>all.filter(x=>(k==='xch')===(x.type==='XCH')&&!decisionOf(x.id)).length;
  const list=all.filter(x=>(kind==='xch')===(x.type==='XCH')).filter(x=>filt==='all'||!decisionOf(x.id)).sort((a,b)=>(filt==='wait'?a.from.localeCompare(b.from):b.created.localeCompare(a.created)));
  const n=list.filter(x=>!decisionOf(x.id)).length;
  let h=`<div class="segtabs"><button data-rk="leave" aria-pressed="${kind==='leave'}">Congés${nk('leave')?` <span class="badge">${nk('leave')}</span>`:''}</button><button data-rk="xch" aria-pressed="${kind==='xch'}">Échanges${nk('xch')?` <span class="badge">${nk('xch')}</span>`:''}</button><button data-rk="hist" aria-pressed="false">Historique</button></div>
  <section class="panel"><div class="bar" style="justify-content:space-between"><h3>${kind==='xch'?'Demandes d\'échange':'Demandes de congés'}</h3>
    <div class="pills"><button class="pill" data-rf="wait" aria-pressed="${filt==='wait'}">En attente (${nk(kind)})</button><button class="pill" data-rf="all" aria-pressed="${filt==='all'}">Toutes</button></div></div>
    ${list.length?`<div class="list">${list.map(x=>{const d=decisionOf(x.id);return `<div class="it req"><span class="chip ${x.type==='XCH'?'k-XCH':kClass(x.type)}">${x.type==='XCH'?'⇄':esc(chipText(x.type))}</span>
      <div class="when"><b style="color:var(--fg)">${esc(x.pname)}</b> · ${reqLabel(x)}
      ${x.msg?`<div class="msg">« ${esc(x.msg)} »</div>`:''}<div class="stamp">envoyée le ${fmtStamp(x.created)}${x.acc?' · '+esc(x.acc):''}</div></div>
      <div class="stc">${d?statusHtml(x.id):`<div class="bar"><button class="btn small" data-pv="${esc(x.id)}">👁 Visualiser</button><button class="btn small primary" data-ok="${esc(x.id)}">Accepter</button><button class="btn small" data-no="${esc(x.id)}">Refuser</button></div>`}</div><button class="xdel" data-rdel="${esc(x.id)}" title="Supprimer la demande" aria-label="Supprimer">×</button></div>`}).join('')}</div>`:`<p>${filt==='wait'?'Aucune demande en attente.':'Aucune demande pour l\'instant.'}</p>`}
    <p class="note">${kind==='xch'?'Accepter un échange modifie directement les shifts des personnes concernées dans le planning.':'Accepter une demande la pose directement dans le planning, du lundi au vendredi hors fériés.'}</p></section>`;
  $('#main').innerHTML=h;
  document.querySelectorAll('[data-rf]').forEach(b=>b.onclick=()=>{S.rqf=b.dataset.rf;render()});
  document.querySelectorAll('[data-rk]').forEach(b=>b.onclick=()=>{S.rqk=b.dataset.rk;render()});
  const find=id=>all.find(x=>x.id===id);
  document.querySelectorAll('[data-ok]').forEach(b=>b.onclick=()=>acceptReq(find(b.dataset.ok)));
  document.querySelectorAll('[data-no]').forEach(b=>b.onclick=()=>refuseReq(find(b.dataset.no)));
  document.querySelectorAll('[data-pv]').forEach(b=>b.onclick=()=>previewReq(find(b.dataset.pv)));
  document.querySelectorAll('[data-rdel]').forEach(b=>b.onclick=()=>{const x=find(b.dataset.rdel);
    confirmBox('Supprimer cette demande ?',`${x.pname} · ${reqLabel(x).replace(/<[^>]+>/g,'')}. Elle disparaît aussi de la liste de ${x.pname}.${decisionOf(x.id)?' La décision reste dans l\'historique.':''}`,'Supprimer',async()=>{await mgrDeleteReq(x);toast('Demande supprimée')})});
}
// Suppressions par le management
async function mgrDeleteReq(x){
  const doc=(S.reqs||[]).find(r=>r.uid===x.uid);if(!doc)return;
  const items=(doc.items||[]).filter(i=>i.id!==x.id);doc.items=items;const data={...doc,items};delete data.uid;render();
  queue=queue.then(()=>S.db.doc('requests/'+x.uid).set(data)).catch(e=>{toast('Échec de la suppression, réessaie');console.error(e)});return queue;
}
async function mgrDeleteDec(x){
  const cur={...((S.decByUid||{})[x.uid]||{})};delete cur[x.id];S.decByUid={...(S.decByUid||{}),[x.uid]:cur};
  const all={...(S.decisions||{})};delete all[x.id];S.decisions=all;S.decAll={...(S.decAll||{})};delete S.decAll[x.id];render();
  queue=queue.then(()=>S.db.doc('decisions/'+x.uid).set(cur)).catch(e=>{toast('Échec de la suppression, réessaie');console.error(e)});return queue;
}
function reqDays(x){return daysBetween(x.from,x.to).filter(d=>d>=S.cfg.start&&d<=S.cfg.end&&(x.type==='R'||x.type==='WO'||(dow(d)<5&&!holiday(d))))}
// Code posé dans le planning pour une demande : un « off » est un repos fixé (non recalculé).
function reqCode(t){return t==='R'?'R*':t}
async function acceptReq(x){
  closeSheet();
  if(x.type==='XCH'){const patch={};const mods=reqMods(x);for(const p in mods){patch[p]={};for(const d in mods[p])patch[p][d]=LEAVE.includes(mods[p][d])||mods[p][d]==='R'?mods[p][d]:mods[p][d]+'*'}
    await saveCells(patch);if(x.msg)await saveNote(x.pid,x.from,'Échange : '+x.msg);await saveDecision(x,{status:'ok',at:new Date().toISOString()});toast('Échange accepté et appliqué au planning');return}
  const days=reqDays(x);
  if(days.length){const patch={};days.forEach(d=>patch[d]=reqCode(x.type));await saveCells({[x.pid]:patch});if(x.msg&&x.type==='RECUP')await saveNote(x.pid,days[0],x.msg)}
  await saveDecision(x,{status:'ok',at:new Date().toISOString()});
  toast(days.length?'Demande acceptée et posée dans le planning':'Demande acceptée (dates hors du planning actuel : pose-la quand le mois sera créé)');
}
function refuseReq(x){const m=$('#modal');
  m.innerHTML=`<div class="sheet" role="dialog" aria-modal="true"><div><h3>Refuser la demande</h3><div class="sub">${esc(x.pname)} · ${reqLabel(x)}</div></div>
    <div><label for="no-c">Message pour ${esc(x.pname)} (facultatif)</label><textarea id="no-c" rows="2" placeholder="Ex. déjà deux personnes en congé cette semaine"></textarea></div>
    <div class="row"><button class="btn" data-x="close">Annuler</button><button class="btn primary" id="no-go">Refuser</button></div></div>`;
  m.hidden=false;m.querySelector('[data-x="close"]').onclick=closeSheet;
  $('#no-go').onclick=async()=>{const c=$('#no-c').value.trim();closeSheet();await saveDecision(x,{status:'no',comment:c,at:new Date().toISOString()});toast('Demande refusée')};
  $('#no-c').focus();
}
// Aperçu : le planning des semaines concernées avec la demande posée « pour de faux ».
function previewReq(x){
  const cfg=S.cfg,rows=allRows(),m=$('#modal');
  let a=mondayOf(x.from),b=dAdd(mondayOf(x.to),6);if(a<cfg.start)a=cfg.start;if(b>cfg.end)b=cfg.end;
  const mods=reqMods(x);const vdays=new Set(Object.values(mods).flatMap(o=>Object.keys(o)));
  const body=a>b?'<p class="note">Ces dates ne sont pas encore dans le planning. Tu pourras voir l\'impact quand le mois sera préparé.</p>':(()=>{
    const days=daysBetween(a,b);const today=todayStr();
    const vc=JSON.parse(JSON.stringify(S.cells||{}));for(const p in mods){vc[p]=vc[p]||{};for(const d in mods[p])vc[p][d]=mods[p][d]}
    const before=days.map(d=>filtered(checkDay(cfg,S.cells,d),d)),after=days.map(d=>filtered(checkDay(cfg,vc,d),d));
    const cell=(r,d)=>{const virt=!!(mods[r.id]&&mods[r.id][d]!==undefined);const c=rawCode((vc[r.id]||{})[d])||'R';const old=rawCode(((S.cells||{})[r.id]||{})[d])||'R';
      const txt=(c==='R'&&dow(d)>4)?'':esc(chipText(c));
      return `<td class="k ${kClass(c)} ${dow(d)>4?'we':''} ${virt?'virt':''}" title="${esc(r.name)} · ${fmtDay(d)} : ${esc(codeLabel(c))}${virt?' (au lieu de '+esc(codeLabel(old))+')':''}"><span class="cell">${txt}</span></td>`};
    let hg=`<table class="mgrid"><colgroup><col class="c-name">${days.map(()=>'<col>').join('')}</colgroup><thead><tr><th></th>${days.map(d=>`<th class="${dow(d)>4?'we':''} ${dow(d)===0?'mon':''} ${d===today?'today':''}"><span class="dn">${holiday(d)?'férié':DAYN[dow(d)].slice(0,2)}</span><span class="dd">${new Date(dParse(d)).getUTCDate()}</span></th>`).join('')}</tr></thead><tbody>
      ${rows.map(r=>`<tr class="${r.dir?'dir':''} ${r.id===x.pid?'hl':''}"><th class="name">${esc(r.name)}</th>${days.map(d=>cell(r,d)).join('')}</tr>`).join('')}
      <tr class="cov"><th class="name">Contrôle</th>${days.map((d,i)=>`<td title="${esc([...after[i].bad,...after[i].warn].join(' · '))}">${dotHtml(after[i])}</td>`).join('')}</tr></tbody></table>`;
    let vg=`<table><colgroup><col class="c-day">${rows.map(()=>'<col>').join('')}<col class="c-chk"></colgroup><thead><tr><th></th>${rows.map(r=>`<th class="${r.dir?'dir':''} ${r.id===x.pid?'hl':''}"><span>${esc(r.name)}</span></th>`).join('')}<th></th></tr></thead><tbody>
      ${days.map((d,i)=>`<tr class="${dow(d)>4?'we':''} ${dow(d)===0&&i>0?'mon':''}"><th class="day"><small>${DAYN[dow(d)].slice(0,2)}</small>${new Date(dParse(d)).getUTCDate()}</th>${rows.map(r=>cell(r,d)).join('')}<td class="chk">${dotHtml(after[i])}</td></tr>`).join('')}</tbody></table>`;
    const fresh=days.map((d,i)=>({d,n:[...after[i].bad,...after[i].warn].filter(t=>![...before[i].bad,...before[i].warn].includes(t)),bad:after[i].bad.filter(t=>!before[i].bad.includes(t))})).filter(z=>z.n.length);
    const impact=fresh.length?`<ul class="alerts pv">${fresh.map(z=>`<li><b>${DAYN[dow(z.d)]} ${new Date(dParse(z.d)).getUTCDate()}</b>${z.n.map(t=>`<span class="${z.bad.includes(t)?'a-bad':'a-warn'}">${esc(t)}</span>`).join('')}</li>`).join('')}</ul>`:'<div class="allok">Aucun manque créé : les shifts restent couverts.</div>';
    return `<div class="board pv"><div class="hgrid">${hg}</div><div class="vgrid">${vg}</div></div><h4 class="pvh">Si tu acceptes</h4>${impact}`;
  })();
  m.innerHTML=`<div class="sheet wide" role="dialog" aria-modal="true" aria-label="Aperçu de la demande">
    <div class="pvhead"><span class="chip ${x.type==='XCH'?'k-XCH':kClass(x.type)}">${x.type==='XCH'?'⇄':esc(chipText(x.type))}</span><div><h3>${esc(x.pname)}</h3><div class="sub">${reqLabel(x)}${x.msg?' · « '+esc(x.msg)+' »':''}</div></div></div>
    <p class="note">Les cases en pointillés montrent la demande posée virtuellement. Rien n'est enregistré tant que tu n'as pas accepté.</p>
    ${body}
    <div class="row"><button class="btn" data-x="close">Fermer</button><span style="flex:1"></span><button class="btn" id="pv-no">Refuser</button><button class="btn primary" id="pv-ok">Accepter</button></div></div>`;
  m.hidden=false;m.querySelector('[data-x="close"]').onclick=closeSheet;
  $('#pv-ok').onclick=()=>acceptReq(x);$('#pv-no').onclick=()=>refuseReq(x);$('#pv-ok').focus();
}
// Chaque réponse est rangée dans le dossier privé de la personne : decisions/{son compte}.
// Seuls cette personne et le management peuvent la lire.
function saveDecision(x,d){
  d={...d,req:{type:x.type,from:x.from,to:x.to,days:x.days||0,pid:x.pid,msg:x.msg||'',created:x.created||'',...(x.type==='XCH'?{mine:x.mine,want:x.want,with:x.with||''}:{})}};
  S.decisions={...(S.decisions||{}),[x.id]:d};
  const cur={...((S.decByUid||{})[x.uid]||{}),[x.id]:d};S.decByUid={...(S.decByUid||{}),[x.uid]:cur};render();
  queue=queue.then(()=>S.db.doc('decisions/'+x.uid).set(cur)).catch(e=>{toast('Échec de l\'enregistrement, réessaie');console.error(e)});
  return queue;
}
// Reprise des anciennes réponses (un seul document lisible par tous) vers les dossiers privés, puis effacement.
S.decMine={};S.decAll={};S.decByUid={};S.decOld=null;
function mergeDecisions(){S.decisions={...(S.decOld||{}),...S.decAll,...S.decMine}}
async function migrateDecisions(){
  if(!S.canEdit||!S.decOld||!S.reqs||S.migrating)return;
  const old=S.decOld;const ids=Object.keys(old);if(!ids.length)return;
  S.migrating=true;const per={};
  for(const r of S.reqs)for(const it of r.items||[])if(old[it.id]){(per[r.uid]=per[r.uid]||{})[it.id]=old[it.id]}
  try{for(const uid in per){const cur={...(S.decByUid[uid]||{}),...per[uid]};S.decByUid[uid]=cur;await S.db.doc('decisions/'+uid).set(cur)}
    await S.db.doc('planning/decisions').set({});S.decOld={};}catch(e){console.error(e)}
  S.migrating=false;
}


// ---------- historique des décisions (management) ----------
function renderHist(all){
  const rows=allRows();const byId={};for(const x of all)byId[x.id]=x;
  const items=[];const seen=new Set();
  for(const uid in S.decByUid||{})for(const rid in S.decByUid[uid]){const d=S.decByUid[uid][rid];if(!d||seen.has(rid))continue;
    const live=byId[rid];const r=d.req||live;if(!r)continue;seen.add(rid);
    const pid=r.pid||(live&&live.pid);const p=rows.find(z=>z.id===pid);
    items.push({...r,id:rid,uid,pid,pname:p?p.name:'Inconnu',dec:d,removed:!live})}
  const who=S.histP||'',st=S.histS||'all';
  const list=items.filter(x=>!who||x.pid===who||(x.type==='XCH'&&x.with===who)).filter(x=>st==='all'||x.dec.status===st)
    .sort((a,b)=>String(b.dec.at||'').localeCompare(String(a.dec.at||'')));
  const nOk=items.filter(x=>(!who||x.pid===who||x.with===who)&&x.dec.status==='ok').length,nNo=items.filter(x=>(!who||x.pid===who||x.with===who)&&x.dec.status==='no').length;
  const tabs=`<div class="segtabs"><button data-rk="leave" aria-pressed="false">Congés</button><button data-rk="xch" aria-pressed="false">Échanges</button><button data-rk="hist" aria-pressed="true">Historique</button></div>`;
  $('#main').innerHTML=`${tabs}<section class="panel"><div class="bar" style="justify-content:space-between"><h3>Historique des demandes</h3>
    <div class="bar"><select id="hp" aria-label="Personne"><option value="">Toute l'équipe</option>${rows.map(r=>`<option value="${esc(r.id)}" ${who===r.id?'selected':''}>${esc(r.name)}</option>`).join('')}</select>
    <div class="pills"><button class="pill" data-hs="all" aria-pressed="${st==='all'}">Toutes (${nOk+nNo})</button><button class="pill" data-hs="ok" aria-pressed="${st==='ok'}">Acceptées (${nOk})</button><button class="pill" data-hs="no" aria-pressed="${st==='no'}">Refusées (${nNo})</button></div></div></div>
    ${list.length?`<div class="list">${list.map(x=>`<div class="it req"><span class="chip ${x.type==='XCH'?'k-XCH':kClass(x.type)}">${x.type==='XCH'?'⇄':esc(chipText(x.type))}</span>
      <div class="when"><b style="color:var(--fg)">${esc(x.pname)}</b> · ${reqLabel(x)}${x.msg?`<div class="msg">« ${esc(x.msg)} »</div>`:''}
      <div class="stamp">envoyée le ${fmtStamp(x.created)}${x.removed?' · retirée depuis de sa liste':''}</div></div>
      <div class="stc">${x.dec.status==='ok'?'<span class="st ok">Acceptée</span>':'<span class="st no">Refusée</span>'}${x.dec.at?`<div class="stamp">le ${fmtStamp(x.dec.at)}</div>`:''}${x.dec.comment?`<div class="note">${esc(x.dec.comment)}</div>`:''}</div><button class="xdel" data-hdel="${esc(x.id)}" title="Retirer de l'historique" aria-label="Supprimer">×</button></div>`).join('')}</div>`:`<p>${who?'Aucune demande traitée pour cette personne.':'Aucune demande traitée pour l\'instant.'}</p>`}
    <p class="note">Visible seulement par le management. Les échanges apparaissent aussi chez la personne avec qui le shift a été échangé.</p></section>`;
  document.querySelectorAll('[data-rk]').forEach(b=>b.onclick=()=>{S.rqk=b.dataset.rk;render()});
  document.querySelectorAll('[data-hs]').forEach(b=>b.onclick=()=>{S.histS=b.dataset.hs;render()});
  $('#hp').onchange=e=>{S.histP=e.target.value;render()};
  document.querySelectorAll('[data-hdel]').forEach(b=>b.onclick=()=>{const x=items.find(z=>z.id===b.dataset.hdel);
    confirmBox('Retirer de l\'historique ?',`${x.pname} · ${reqLabel(x).replace(/<[^>]+>/g,'')}. La décision est effacée et la demande retirée de la liste de ${x.pname}. Le planning ne change pas.`,'Retirer',async()=>{await mgrDeleteDec(x);if(!x.removed)await mgrDeleteReq(x);toast('Retirée de l\'historique')})});
}

// =====================================================================
// Récups des fériés, alertes approuvées, mois à venir, récap des shifts
// =====================================================================

// ---------- alertes de contrôle approuvées par le management ----------
S.approvals=S.approvals||{};
function isApproved(d,t){return ((S.approvals||{})[d]||[]).includes(t)}
async function approveAlert(d,t,undo){
  const a=JSON.parse(JSON.stringify(S.approvals||{}));const l=new Set(a[d]||[]);undo?l.delete(t):l.add(t);
  if(l.size)a[d]=[...l];else delete a[d];S.approvals=a;render();
  queue=queue.then(()=>S.db.doc('planning/approvals').set(a)).catch(e=>{toast('Échec de l\'enregistrement, réessaie');console.error(e)});return queue;
}
function draftAlertsHtml(){
  const cfg=S.cfg,cells=S.cells||{};const m0=todayStr().slice(0,7)+'-01';const from=m0>cfg.start?m0:cfg.start;const out=[];
  for(const d of daysBetween(from,cfg.end)){
    if(isBlankDay(d)||cfg.people.every(p=>!((cells[p.id]||{})[d])))continue;
    const k=checkDay(cfg,cells,d);const skip=allRows().filter(r=>noteOf(r.id,d)).map(r=>r.name+' : ');
    for(const [lvl,list] of [['bad',k.bad],['warn',k.warn]])for(const t of list){if(skip.some(p=>t.startsWith(p)))continue;out.push({d,t,lvl,ok:isApproved(d,t)})}
  }
  const todo=out.filter(x=>!x.ok),done=out.filter(x=>x.ok);
  return `<details class="panel dreqs compact" data-pk="alerts" ${panelOpen('alerts',true)?'open':''}><summary><b>Alertes de contrôle</b> <span class="badge on">${todo.length}</span> <span class="note">« Approuver » la retire du planning pour tout le monde</span></summary>
    ${todo.length?`<div class="list alist">${todo.map(x=>`<div class="it alrow"><b class="ad">${DAYN[dow(x.d)]} ${fmtDay(x.d)}</b><span class="${x.lvl==='bad'?'a-bad':'a-warn'}">${esc(x.t)}</span><span class="sp"></span><button class="btn small" data-apv="${x.d}" data-apt="${esc(x.t)}">Approuver</button></div>`).join('')}</div>`:'<p>Aucune alerte à vérifier.</p>'}
    ${done.length?`<details class="adv"><summary>${done.length} alerte${done.length>1?'s':''} approuvée${done.length>1?'s':''}</summary><div class="list">${done.map(x=>`<div class="it alrow"><b class="ad">${DAYN[dow(x.d)]} ${fmtDay(x.d)}</b><span class="note">${esc(x.t)}</span><span class="sp"></span><button class="btn small ghost" data-apu="${x.d}" data-apt="${esc(x.t)}">Annuler</button></div>`).join('')}</div></details>`:''}</details>`;
}
function bindDraftAlerts(){
  document.querySelectorAll('[data-apv]').forEach(b=>b.onclick=()=>approveAlert(b.dataset.apv,b.dataset.apt));
  document.querySelectorAll('[data-apu]').forEach(b=>b.onclick=()=>approveAlert(b.dataset.apu,b.dataset.apt,true));
}

// ---------- récups des jours fériés (management) ----------
S.recups=S.recups||{};
function recupTableHtml(){
  const t0=todayStr();const y=S.recY||String(Number(t0.slice(0,4))+(t0.slice(5,7)>='10'?1:0));S.recY=y;
  const hols=genevaHolidays(Number(y)).filter(h=>dow(h.d)<5||true);const rows=S.cfg.people;const cells=S.cells||{};
  const years=[...new Set([t0.slice(0,4),String(Number(t0.slice(0,4))+1),S.cfg.start.slice(0,4),S.cfg.end.slice(0,4)])].sort();
  const worked=(r,h)=>WORK.includes(rawCode((cells[r.id]||{})[h.d]));
  const cell=(r,h)=>{const c=rawCode((cells[r.id]||{})[h.d]);if(!worked(r,h))return `<td class="off">${c?`<span class="rc">${esc(chipText(c))}</span>`:''}</td>`;
    const nt=((S.recups[r.id]||{})[h.d])||'';const iso=/^\d{4}-\d{2}-\d{2}$/.test(nt);
    return `<td class="wk ${nt?'done':''}"><span class="chip mini ${kClass(c)}">${esc(chipText(c))}</span>${iso||!nt?`<button type="button" class="dp rdp" value="${iso?nt:''}" data-rp="${esc(r.id)}" data-rd="${h.d}" data-mark="${esc(r.id)}" data-view="${h.d}" aria-label="Jour de récup de ${esc(r.name)} pour ${esc(h.label)}"></button>`:`<span class="rtxt">${esc(nt)}</span>`}${nt?`<button type="button" class="rx" data-rxp="${esc(r.id)}" data-rxd="${h.d}" title="Effacer" aria-label="Effacer">×</button>`:''}</td>`};
  const sum=r=>{const w=hols.filter(h=>worked(r,h)).length;const n=hols.filter(h=>worked(r,h)&&((S.recups[r.id]||{})[h.d]||'').trim()).length;return {w,n}};
  const short={'Nouvel An':'Nouvel An','Vendredi saint':'Ven. saint','Lundi de Pâques':'Lun. Pâques','Ascension':'Ascension','Lundi de Pentecôte':'Lun. Pentecôte','Fête nationale':'1er août','Jeûne genevois':'Jeûne gen.','Noël':'Noël','Restauration de la République':'Restauration'};
  return `<details class="panel dreqs recups" data-pk="recups" ${panelOpen('recups',false)?'open':''}><summary><b>Récups des jours fériés</b> <span class="note">fériés de Genève ${y}</span></summary>
    <div class="bar rbar"><label class="pubsel"><span>Année</span><select id="rec-y">${years.map(v=>`<option ${v===y?'selected':''}>${v}</option>`).join('')}</select></label><span class="note">Seules les personnes qui ont travaillé un férié ont une case : choisis le jour où la récup est prise.</span></div>
    <div class="scroll"><table class="rtable"><thead><tr><th></th>${hols.map(h=>`<th title="${esc(h.label)} · ${DAYN[dow(h.d)]} ${fmtDay(h.d)}">${esc(short[h.label]||h.label)}<small>${fmtDay(h.d)}</small></th>`).join('')}<th>Récups</th></tr></thead>
    <tbody>${rows.map(r=>{const s=sum(r);return `<tr><th>${esc(r.name)}</th>${hols.map(h=>cell(r,h)).join('')}<td class="rsum ${s.w&&s.n<s.w?'due':''}">${s.w?s.n+'/'+s.w:'—'}</td></tr>`}).join('')}</tbody></table></div></details>`;
}
function saveRecup(p,d,v){
  const r=JSON.parse(JSON.stringify(S.recups||{}));r[p]=r[p]||{};if(v)r[p][d]=v;else delete r[p][d];S.recups=r;render();
  queue=queue.then(()=>S.db.doc('planning/recups').set(r)).catch(e=>{toast('Échec de l\'enregistrement, réessaie');console.error(e)});return queue;
}
function bindRecups(){
  const ys=$('#rec-y');if(ys)ys.onchange=e=>{S.recY=e.target.value;render()};
  document.querySelectorAll('.rdp').forEach(b=>b.onchange=()=>{saveRecup(b.dataset.rp,b.dataset.rd,b.value);toast('Récup notée : '+fmtDay(b.value))});
  document.querySelectorAll('[data-rxp]').forEach(b=>b.onclick=()=>saveRecup(b.dataset.rxp,b.dataset.rxd,''));
}

// ---------- mois pas encore publiés : congés, wish et off déjà acceptés ----------
S.future=S.future||{};
function futureMonths(){const c=S._cfg||S.cfg;const out=[];let m=nextMonth(c.end.slice(0,7));const last=c.end.slice(0,4)+'-12';
  const lim=(String(Number(todayStr().slice(0,4)))+'-12')>last?String(Number(todayStr().slice(0,4)))+'-12':last;
  while(m<=lim){out.push(m);m=nextMonth(m)}return out}
function isFutureDay(d){return S.mode!=='draft'&&S._cfg&&d>S._cfg.end}
// Le management tient à jour la liste des absences acceptées au-delà du planning publié (lisible par l'équipe).
function syncFuture(){
  if(!S.canEdit||!S.db||!S.reqs||!S._cfg||S._futSaving)return;
  const end=S._cfg.end;const map={};
  for(const r of S.reqs)for(const x of r.items||[]){const d=decisionOf(x.id);if(!d||d.status!=='ok'||x.type==='XCH'||x.to<=end)continue;
    for(const day of daysBetween(x.from>end?x.from:dAdd(end,1),x.to)){if(x.type!=='R'&&x.type!=='WO'&&(dow(day)>4||holiday(day)))continue;(map[r.pid]=map[r.pid]||{})[day]=x.type==='R'?'R*':x.type}}
  if(JSON.stringify(map)===JSON.stringify(S.future||{}))return;
  S._futSaving=true;S.future=map;
  S.db.doc('planning/future').set(map).catch(e=>console.error(e)).finally(()=>{S._futSaving=false});
}

// ---------- mois précédent (lecture seule) au-dessus du mois travaillé ----------
function prevMonthHtml(){
  const cfg=S.cfg;const pm=dFmt(dParse(S.month+'-01')-864e5).slice(0,7);if(pm+'-31'<cfg.start)return '';
  let a=pm+'-01',b=lastDay(pm);if(a<cfg.start)a=cfg.start;const days=daysBetween(a,b);const rows=allRows();const cells=S.cells||{};
  const t=`<table class="mgrid mini"><colgroup><col class="c-name">${days.map(()=>'<col>').join('')}</colgroup><thead><tr><th></th>${days.map(d=>`<th class="${dow(d)>4?'we':''}"><span class="dn">${DAYN[dow(d)].slice(0,1)}</span><span class="dd">${new Date(dParse(d)).getUTCDate()}</span></th>`).join('')}</tr></thead>
    <tbody>${rows.map(r=>`<tr class="${r.dir?'dir':''}"><th class="name">${esc(r.name)}</th>${days.map(d=>{const v=(cells[r.id]||{})[d];const c=rawCode(v);return `<td class="k ${v?kClass(c):'k-blank'} ${dow(d)>4?'we':''}" title="${esc(r.name)} · ${fmtDay(d)} : ${esc(c?codeLabel(c):'—')}">${c&&!(c==='R'&&dow(d)>4)?esc(chipText(c)):''}</td>`}).join('')}</tr>`).join('')}</tbody></table>`;
  return `<details class="card prevm" ${S.prevOpen===false?'':'open'}><summary>Mois précédent : ${monthLabel(pm).toLowerCase()} <span class="note">(lecture seule, pour suivre l'enchaînement des shifts)</span></summary><div class="board">${t}</div></details>`;
}

// ---------- récap des shifts par personne (à droite du planning) ----------
function recapHtml(days){
  const rows=allRows().filter(r=>!r.dir);const cells=S.cells||{};
  const cnt=r=>{const o={TOT:0,ADM:0,MT:0,PERM:0};for(const d of days){const c=rawCode((cells[r.id]||{})[d]);if(o[c]!==undefined)o[c]++}return o};
  return `<aside class="card recap"><table><thead><tr><th></th>${WORK.map(k=>`<th><span class="chip mini ${kClass(k)}">${k}</span></th>`).join('')}</tr></thead>
    <tbody>${rows.map(r=>{const o=cnt(r);return `<tr class="${S.hl===r.id?'hl':''}"><td>${esc(r.name)}</td>${WORK.map(k=>`<td>${o[k]||'<span class="z">0</span>'}</td>`).join('')}</tr>`}).join('')}</tbody></table></aside>`;
}

// Panneaux repliables du prévisionnel : on garde ouvert/fermé entre deux affichages.
S.panels=S.panels||{};
function panelOpen(k,def){return S.panels[k]===undefined?def:S.panels[k]}
document.addEventListener('toggle',e=>{const d=e.target;if(d&&d.dataset&&d.dataset.pk)S.panels[d.dataset.pk]=d.open},true);
// ---------- stockage partagé ----------
let queue=Promise.resolve();
function save(doc,data){
  if(!S.db){toast('Enregistrement impossible : planning non connecté');return Promise.resolve()}
  if(doc==='config')S._cfg=data;if(doc==='grid'){S._cells=data.cells;if(data.notes)S._notes=data.notes}render();
  queue=queue.then(()=>S.db.doc('planning/'+doc).set(data)).catch(e=>{toast(e&&e.code==='permission-denied'?'Seul le manager peut modifier le planning':'Échec de l\'enregistrement, réessaie');console.error(e)});
  return queue;
}
function saveNote(p,d,text){
  if(!S.db){toast('Enregistrement impossible : planning non connecté');return Promise.resolve()}
  S.notes=S.notes||{};S.notes[p]={...(S.notes[p]||{}),[d]:text};render();
  if(S.mode==='draft')return patchDraft('notes',{[p]:{[d]:text}});
  queue=queue.then(()=>S.db.doc('planning/grid').update({notes:{[p]:{[d]:text}}})).catch(e=>{toast(e&&e.code==='permission-denied'?'Seul le manager peut modifier le planning':'Échec de l\'enregistrement, réessaie');console.error(e)});
  return queue;
}
function saveCells(patch){
  if(!S.db){toast('Enregistrement impossible : planning non connecté');return Promise.resolve()}
  for(const p in patch){S.cells[p]={...(S.cells[p]||{}),...patch[p]}}render();
  if(S.mode==='draft')return patchDraft('cells',patch);
  queue=queue.then(()=>S.db.doc('planning/grid').update({cells:patch})).catch(e=>{toast(e&&e.code==='permission-denied'?'Seul le manager peut modifier le planning':'Échec de l\'enregistrement, réessaie');console.error(e)});
  return queue;
}
async function initPlanning(){
  const cfg={start:'2026-11-16',end:'2026-12-31',people:['Laurent','Emeline','Renata','Charlotte','Dorian','Marielle','Romain','Marie'].map((n,i)=>({id:'p'+(i+1),name:n,pos:i})),director:{id:'dir',name:'Mejdi'},shifts:DEFAULT_SHIFTS,holidays:[{d:'2026-12-25',label:'Noël'},{d:'2026-12-31',label:'Restauration genevoise'}],balances:{}};
  await save('config',cfg);await save('grid',{cells:generate(cfg,{},cfg.start)});
}
const fbApp=initializeApp(firebaseConfig);const auth=getAuth(fbApp);const fs=getFirestore(fbApp);
setPersistence(auth,browserLocalPersistence).catch(()=>{});auth.languageCode='fr';
const MGR=(MANAGERS||[]).map(e=>String(e).trim().toLowerCase());
const wrap=s=>({id:s.id,exists:s.exists(),fromCache:s.metadata.fromCache,data:()=>s.data()});
// Petite interface commune (même forme que la version précédente du planning).
const DB={
  doc:p=>{const r=doc(fs,p);return{
    onSnapshot:(n,e)=>onSnapshot(r,s=>n(wrap(s)),e),
    set:d=>setDoc(r,d),update:d=>setDoc(r,d,{merge:true}),delete:()=>deleteDoc(r),get:()=>getDoc(r).then(wrap)}},
  collection:p=>({onSnapshot:(n,e)=>onSnapshot(collection(fs,p),s=>n({docs:s.docs.map(wrap)}),e)})
};
const TITLES={Laurent:'Head of Sales & Concierge',Mejdi:'Sales & Operations Director',Marielle:'Deputy Head of Sales & Concierge'};
function titleOf(r){return (r&&r.title)||TITLES[r&&r.name]||'Sales & Concierge'}
function norm(s){return String(s||'').normalize('NFD').replace(/[̀-ͯ]/g,'').trim().toLowerCase()}
function guessPerson(prenom){if(!S.cfg)return null;return allRows().find(r=>norm(r.name)===norm(prenom))||null}

// ---------- écran de connexion ----------
function lsGet(k){try{return localStorage.getItem(k)||''}catch(e){return ''}}
function lsSet(k,v){try{v?localStorage.setItem(k,v):localStorage.removeItem(k)}catch(e){}}
function showLinkLogin(msg,sent){
  document.body.classList.add('signedout');
  const pre=lsGet('prenom'),em=lsGet('emailForSignIn');
  $('#main').innerHTML=`<section class="panel login">
    <h3>Connexion</h3><p>Entre ton prénom et ton e-mail : tu reçois un lien de connexion par e-mail. Ton titre et tes droits sont reconnus automatiquement.</p>
    ${msg?`<div class="summary">${msg}</div>`:''}
    <form id="lg" class="step">
      <label class="fl">Prénom<input type="text" id="lg-p" autocomplete="given-name" required value="${esc(pre)}"></label>
      <label class="fl">E-mail<input type="email" id="lg-e" autocomplete="email" inputmode="email" required value="${esc(em)}"></label>
      <button class="btn primary" type="submit" id="lg-go">Recevoir mon lien de connexion</button>
    </form>
    ${sent||lsGet('emailForSignIn')?`<details class="adv"${sent?' open':''}><summary>Appli sur l'écran d'accueil (iPhone) ?</summary>
      <p class="note" style="margin:8px 0">Le lien s'ouvre dans Safari. Pour te connecter dans l'appli : dans l'e-mail, garde le doigt appuyé sur le lien, choisis « Copier le lien », puis colle-le ici.</p>
      <div class="dates"><input type="url" id="lg-l" placeholder="Colle le lien ici" style="flex:1;min-width:0"><button class="btn" id="lg-lgo">Se connecter</button></div></details>`:''}
    <p class="note">Ouvre le lien reçu sur cet appareil. Pas de mot de passe à retenir.</p></section>`;
  const lb=$('#lg-lgo');if(lb)lb.onclick=async()=>{const link=$('#lg-l').value.trim();const m=lsGet('emailForSignIn')||$('#lg-e').value.trim().toLowerCase();
    if(!isSignInWithEmailLink(auth,link)){toast('Ce n\'est pas un lien de connexion valide');return}
    try{await signInWithEmailLink(auth,m,link);lsSet('emailForSignIn','')}catch(err){console.error(err);toast('Lien expiré ou déjà utilisé : demande un nouveau lien')}};
  $('#lg').onsubmit=async e=>{e.preventDefault();const p=$('#lg-p').value.trim(),m=$('#lg-e').value.trim().toLowerCase();if(!p||!m)return;
    $('#lg-go').disabled=true;
    try{await sendSignInLinkToEmail(auth,m,{url:location.origin+location.pathname,handleCodeInApp:true});lsSet('prenom',p);lsSet('emailForSignIn',m);
      showLinkLogin(`Lien envoyé à <b>${esc(m)}</b>. Ouvre l'e-mail et touche le lien (pense à regarder les indésirables).`,true)}
    catch(err){console.error(err);showLinkLogin('Envoi impossible : vérifie l\'adresse e-mail et réessaie.')}};
}
// Connexion par code à 6 chiffres (si le serveur n'est pas encore configuré, on garde le lien par e-mail).
async function api(path,body){try{const r=await fetch(path,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body)});let j={};try{j=await r.json()}catch(e){}return {status:r.status,...j}}catch(e){return {status:0,error:'Connexion au serveur impossible'}}}
function showLogin(msg){
  if(S.codeOff)return showLinkLogin(msg);
  document.body.classList.add('signedout');
  const pre=lsGet('prenom'),em=lsGet('emailForSignIn');
  $('#main').innerHTML=`<section class="panel login">
    <h3>Connexion</h3><p>Entre ton prénom et ton e-mail : tu reçois un code à 6 chiffres. Ton titre et tes droits sont reconnus automatiquement.</p>
    ${msg?`<div class="summary">${msg}</div>`:''}
    <form id="lg" class="step">
      <label class="fl">Prénom<input type="text" id="lg-p" autocomplete="given-name" required value="${esc(pre)}"></label>
      <label class="fl">E-mail<input type="email" id="lg-e" autocomplete="email" inputmode="email" required value="${esc(em)}"></label>
      <button class="btn primary" type="submit" id="lg-go">Recevoir mon code</button>
    </form><p class="note">Pas de mot de passe à retenir.</p></section>`;
  $('#lg').onsubmit=async e=>{e.preventDefault();const p=$('#lg-p').value.trim(),m=$('#lg-e').value.trim().toLowerCase();if(!p||!m)return;
    $('#lg-go').disabled=true;$('#lg-go').textContent='Envoi…';
    const r=await api('/api/code/send',{email:m});
    if(r.status===503||r.status===404){S.codeOff=true;lsSet('prenom',p);lsSet('emailForSignIn',m);showLinkLogin();return $('#lg').requestSubmit()}
    if(!r.ok){showLogin(esc(r.error||'Envoi impossible, réessaie.'));return}
    lsSet('prenom',p);lsSet('emailForSignIn',m);showCode(m)};
}
function showCode(m,msg){
  $('#main').innerHTML=`<section class="panel login">
    <h3>Code envoyé</h3><p>Un code à 6 chiffres vient d'être envoyé à <b style="color:var(--fg)">${esc(m)}</b> (regarde aussi les indésirables). Il est valable 10 minutes.</p>
    ${msg?`<div class="summary">${msg}</div>`:''}
    <form id="cd" class="step"><input type="text" id="cd-c" class="codein" inputmode="numeric" autocomplete="one-time-code" pattern="[0-9]*" maxlength="6" placeholder="••••••" aria-label="Code à 6 chiffres" required>
      <button class="btn primary" type="submit" id="cd-go">Se connecter</button></form>
    <div class="bar"><button class="btn small ghost" id="cd-back">‹ Changer d'adresse</button><button class="btn small ghost" id="cd-re">Renvoyer un code</button></div></section>`;
  const inp=$('#cd-c');inp.focus();
  inp.oninput=()=>{inp.value=inp.value.replace(/\D/g,'').slice(0,6);if(inp.value.length===6)$('#cd').requestSubmit()};
  $('#cd-back').onclick=()=>showLogin();
  $('#cd-re').onclick=async()=>{const r=await api('/api/code/send',{email:m});showCode(m,r.ok?'Nouveau code envoyé.':esc(r.error||'Envoi impossible'))};
  $('#cd').onsubmit=async e=>{e.preventDefault();const code=inp.value;if(code.length!==6)return;$('#cd-go').disabled=true;$('#cd-go').textContent='Connexion…';
    const r=await api('/api/code/verify',{email:m,code});
    if(!r.token){showCode(m,esc(r.error||'Code refusé'));return}
    try{await signInWithCustomToken(auth,r.token)}catch(err){console.error(err);showCode(m,'Connexion impossible, demande un nouveau code.')}};
}
async function completeLinkSignIn(){
  if(!isSignInWithEmailLink(auth,location.href))return;
  let m=lsGet('emailForSignIn');
  if(!m){m=(window.prompt?prompt('Confirme ton e-mail pour terminer la connexion'):'')||'';m=m.trim().toLowerCase()}
  try{await signInWithEmailLink(auth,m,location.href);lsSet('emailForSignIn','');history.replaceState(null,'',location.pathname)}
  catch(err){console.error(err);showLogin('Ce lien a expiré ou a déjà servi. Demande un nouveau lien.')}
}

// ---------- en-tête : qui est connecté ----------
function myRow(){if(!S.cfg)return null;const id=myPid();return id?allRows().find(r=>r.id===id):null}
function renderWho(){
  const w=$('#who');if(!w)return;
  if(!S.email){w.innerHTML='';const lo=$('#lo');if(lo)lo.hidden=true;return}
  const r=myRow();
  w.innerHTML=`<span class="wn">${esc(r?r.name:lsGet('prenom')||S.email)}</span><span class="wt">${esc(r?titleOf(r):(S.canEdit?'Manager':''))}</span>`;
  const lo=$('#lo');if(lo){lo.hidden=false;lo.onclick=async()=>{await signOut(auth);location.reload()}}
}

// ---------- accès en attente (personne pas encore reconnue) ----------
function showPending(){
  const p=lsGet('prenom');
  $('#main').innerHTML=`<section class="panel login"><h3>Bonjour ${esc(p||'')}</h3>
    <p>Ton e-mail <b style="color:var(--fg)">${esc(S.email)}</b> n'est pas encore relié à l'équipe. Ta demande d'accès a été envoyée à ${esc('Laurent')} : dès qu'il la valide, cette page s'ouvre automatiquement.</p>
    <div class="bar"><button class="btn" id="lo2">Se déconnecter</button></div></section>`;
  $('#lo2').onclick=async()=>{await signOut(auth);location.reload()};
}

// ---------- panneau « Accès de l'équipe » dans Gestion ----------
function accessPanelHtml(){
  const rows=allRows();const pend=S.access||[];
  return `<section class="panel" style="grid-column:1/-1"><h3>Accès de l'équipe</h3>
    <p>Chaque personne se connecte avec son prénom et son e-mail. Relie ici l'e-mail de chacun : son titre et ses droits s'appliquent automatiquement. Laurent et Mejdi peuvent modifier le planning ; les autres le consultent et font leurs demandes.</p>
    ${pend.length?`<div class="summary"><b>Nouvelles connexions</b><div class="list">${pend.map((a,i)=>{const g=guessPerson(a.prenom);return `<div class="it"><span class="who">${esc(a.prenom||'?')}</span><span class="when">${esc(a.email)}</span>
      <select id="acc-p-${i}" aria-label="Personne">${rows.map(r=>`<option value="${esc(r.id)}" ${g&&g.id===r.id?'selected':''}>${esc(r.name)} · ${esc(titleOf(r))}</option>`).join('')}</select>
      <button class="btn small primary" data-acc="${i}">Autoriser</button><button class="btn small ghost" data-accno="${i}">Ignorer</button></div>`}).join('')}</div></div>`:''}
    <div class="acc">${rows.map(r=>`<div class="accrow"><span class="who">${esc(r.name)}</span><input type="text" id="ti-${esc(r.id)}" value="${esc(titleOf(r))}" aria-label="Titre de ${esc(r.name)}"><input type="email" id="em-${esc(r.id)}" value="${esc(r.email||'')}" placeholder="prenom.nom@…" aria-label="E-mail de ${esc(r.name)}"><span class="note">${MGR.includes(norm(r.email))?'Peut modifier':'Consultation'}</span></div>`).join('')}</div>
    <div class="bar"><button class="btn primary" id="acc-save">Enregistrer les accès</button></div>
  </section>`;
}
async function saveTeam(cfg){
  const all=[...cfg.people,...(cfg.director?[cfg.director]:[])];
  const members=all.filter(r=>r.email).map(r=>({email:norm(r.email),pid:r.id}));
  await save('config',cfg);
  await DB.doc('meta/team').set({emails:members.map(m=>m.email),members});
}
function setPersonField(cfg,pid,fields){
  if(cfg.director&&cfg.director.id===pid)return {...cfg,director:{...cfg.director,...fields}};
  return {...cfg,people:cfg.people.map(p=>p.id===pid?{...p,...fields}:p)};
}
function bindAccessPanel(){
  const rows=allRows();
  const b=$('#acc-save');if(b)b.onclick=async()=>{let cfg=S.cfg;
    for(const r of rows)cfg=setPersonField(cfg,r.id,{title:$('#ti-'+r.id).value.trim()||titleOf(r),email:norm($('#em-'+r.id).value)});
    try{await saveTeam(cfg);toast('Accès enregistrés')}catch(e){console.error(e);toast('Échec de l\'enregistrement')}};
  document.querySelectorAll('[data-acc]').forEach(x=>x.onclick=async()=>{const a=S.access[+x.dataset.acc];const pid=$('#acc-p-'+x.dataset.acc).value;
    let cfg=setPersonField(S.cfg,pid,{email:norm(a.email)});try{await saveTeam(cfg);await DB.doc('access/'+a.uid).delete();toast('Accès autorisé')}catch(e){console.error(e);toast('Échec, réessaie')}});
  document.querySelectorAll('[data-accno]').forEach(x=>x.onclick=async()=>{const a=S.access[+x.dataset.accno];await DB.doc('access/'+a.uid).delete();toast('Demande ignorée')});
}

// ---------- démarrage ----------
let unsubs=[];
function stopAll(){unsubs.forEach(u=>{try{u()}catch(e){}});unsubs=[]}
async function importSeed(){
  const c={...SEED.config};await save('config',c);await save('grid',SEED.grid);
  const all=[...c.people,...(c.director?[c.director]:[])].filter(r=>r.email);const members=all.map(r=>({email:norm(r.email),pid:r.id}));
  await DB.doc('meta/team').set({emails:members.map(m=>m.email),members});toast('Planning importé : toute l\'équipe peut se connecter');
}
function startData(){
  S.db=DB;let got=0;const slow=setTimeout(()=>{S.slow=true;render()},10000);
  const done=()=>{if(++got>=2){clearTimeout(slow);S.loaded=true}};
  unsubs.push(DB.doc('planning/config').onSnapshot(s=>{S.cfg=s.exists?s.data():null;if(!s.fromCache)done();render();renderWho()},e=>{done();console.error(e);render()}));
  unsubs.push(DB.doc('planning/grid').onSnapshot(s=>{S._cells=s.exists?JSON.parse(JSON.stringify(s.data().cells||{})):{};S._notes=s.exists?JSON.parse(JSON.stringify(s.data().notes||{})):{};if(!s.fromCache)done();render()},e=>{done();console.error(e);render()}));
  unsubs.push(DB.doc('planning/approvals').onSnapshot(s=>{S.approvals=s.exists?JSON.parse(JSON.stringify(s.data())):{};render()},e=>console.error(e)));
  unsubs.push(DB.doc('planning/future').onSnapshot(s=>{if(!S._futSaving){S.future=s.exists?JSON.parse(JSON.stringify(s.data())):{};render()}},e=>console.error(e)));
  unsubs.push(DB.doc('decisions/'+S.uid).onSnapshot(s=>{S.decMine=s.exists?JSON.parse(JSON.stringify(s.data())):{};mergeDecisions();render()},e=>console.error(e)));
  unsubs.push(DB.doc('requests/'+S.uid).onSnapshot(s=>{S.mine=s.exists?JSON.parse(JSON.stringify(s.data())):{items:[]};S.mineLoaded=true;render()},e=>{S.mineLoaded=true;S.mine={items:[]};console.error(e);render()}));
  if(S.canEdit){
    unsubs.push(DB.doc('planning/recups').onSnapshot(s=>{S.recups=s.exists?JSON.parse(JSON.stringify(s.data())):{};render()},e=>console.error(e)));
    unsubs.push(DB.doc('planning/draft').onSnapshot(s=>{S.draft=s.exists?JSON.parse(JSON.stringify(s.data())):null;render()},e=>console.error(e)));
    unsubs.push(DB.collection('requests').onSnapshot(s=>{S.reqs=s.docs.map(d=>({uid:d.id,...JSON.parse(JSON.stringify(d.data()))}));render();migrateDecisions()},e=>console.error(e)));
    unsubs.push(DB.collection('decisions').onSnapshot(s=>{S.decAll={};S.decByUid={};for(const d of s.docs){const v=JSON.parse(JSON.stringify(d.data()));S.decByUid[d.id]=v;Object.assign(S.decAll,v)}mergeDecisions();render()},e=>console.error(e)));
    unsubs.push(DB.doc('planning/decisions').onSnapshot(s=>{S.decOld=s.exists?JSON.parse(JSON.stringify(s.data())):null;mergeDecisions();render();migrateDecisions()},e=>console.error(e)));
    unsubs.push(DB.collection('access').onSnapshot(s=>{S.access=s.docs.map(d=>({uid:d.id,...d.data()}));render()},e=>console.error(e)));
  }
}
onAuthStateChanged(auth,async u=>{
  stopAll();
  if(!u){S.email='';document.body.classList.add('signedout');renderWho();showLogin();return}
  S.uid=u.uid;S.email=(u.email||'').toLowerCase();S.canEdit=MGR.includes(S.email);
  // Qui est-ce ? (lien e-mail → personne de l'équipe)
  let team=null;try{const t=await DB.doc('meta/team').get();team=t.exists?t.data():null}catch(e){team=null}
  const m=team&&(team.members||[]).find(x=>x.email===S.email);
  if(!m&&!S.canEdit){
    try{await DB.doc('access/'+S.uid).set({prenom:lsGet('prenom'),email:S.email,at:new Date().toISOString()})}catch(e){console.error(e)}
    document.body.classList.add('signedout');renderWho();showPending();
    let seen=false;unsubs.push(DB.doc('access/'+S.uid).onSnapshot(s=>{if(s.exists)seen=true;else if(seen)location.reload()},()=>{}));return;
  }
  S.myPid=m?m.pid:'';
  document.body.classList.remove('signedout');renderWho();startData();
});
completeLinkSignIn();

// =====================================================================
// Notifications (version en ligne uniquement)
// =====================================================================
const VAPID_KEY='BLT9t1MIER8hPTkcjoQ6XKq4sCxi0ocPqoqnDFWN5EL7HfXkbWrh1Bs9DiDswNvEsi3Fn2mQK3dl7yam5MUAW-g';
const pushOK=()=>'serviceWorker' in navigator&&'PushManager' in window&&'Notification' in window;
const isStandalone=()=>matchMedia('(display-mode: standalone)').matches||navigator.standalone===true;
const isIOS=()=>/iPad|iPhone|iPod/.test(navigator.userAgent)||(navigator.platform==='MacIntel'&&navigator.maxTouchPoints>1);
S.push={state:'?'};
async function pushState(){
  if(!pushOK())return S.push.state=isIOS()&&!isStandalone()?'ios-install':'unsupported';
  if(Notification.permission==='denied')return S.push.state='denied';
  try{const reg=await navigator.serviceWorker.getRegistration('/');const sub=reg&&await reg.pushManager.getSubscription();S.push.state=sub?'on':'off'}catch(e){S.push.state='off'}
  try{const g=await DB.doc('push/'+S.uid).get();S.push.selfToo=!!(g.exists&&g.data().selfToo)}catch(e){}
  return S.push.state;
}
function u8(b64){const p='='.repeat((4-b64.length%4)%4);const s=atob((b64+p).replace(/-/g,'+').replace(/_/g,'/'));return Uint8Array.from(s,c=>c.charCodeAt(0))}
async function saveSub(sub){
  const me=allRows().find(r=>r.id===myPid());const ref=DB.doc('push/'+S.uid);
  let subs=[];try{const g=await ref.get();if(g.exists)subs=JSON.parse(g.data().subs||'[]')}catch(e){}
  const j=sub.toJSON();subs=[j,...subs.filter(s=>s.endpoint!==j.endpoint)].slice(0,5);
  await ref.set({email:S.email,pid:myPid()||'',name:me?me.name:'',subs:JSON.stringify(subs),selfToo:!!S.push.selfToo,at:new Date().toISOString()});
}
async function enablePush(){
  try{
    const reg=await navigator.serviceWorker.register('/sw.js');await navigator.serviceWorker.ready;
    const perm=await Notification.requestPermission();if(perm!=='granted'){toast('Notifications refusées : tu peux les autoriser dans les réglages du téléphone');await pushState();render();return}
    const sub=(await reg.pushManager.getSubscription())||await reg.pushManager.subscribe({userVisibleOnly:true,applicationServerKey:u8(VAPID_KEY)});
    await saveSub(sub);S.push.state='on';render();if(!$('#modal').hidden&&$('.pushsheet'))openPushSheet();toast('Notifications activées sur cet appareil');
  }catch(e){console.error(e);toast('Impossible d\'activer les notifications sur cet appareil')}
}
async function disablePush(){
  try{const reg=await navigator.serviceWorker.getRegistration('/');const sub=reg&&await reg.pushManager.getSubscription();
    if(sub){const ep=sub.endpoint;await sub.unsubscribe();const ref=DB.doc('push/'+S.uid);const g=await ref.get();if(g.exists){const subs=JSON.parse(g.data().subs||'[]').filter(s=>s.endpoint!==ep);await ref.set({...g.data(),subs:JSON.stringify(subs)})}}
    S.push.state='off';render();if(!$('#modal').hidden&&$('.pushsheet'))openPushSheet();toast('Notifications désactivées sur cet appareil')}catch(e){console.error(e)}
}
function pushCardHtml(){
  const st=S.push.state;
  const txt={on:'Activées sur cet appareil : réponses à tes demandes, publication du planning, changements de tes shifts.',off:'Reçois une notification quand ta demande reçoit une réponse, quand le planning est publié ou quand un de tes shifts change.',
    denied:'Bloquées par le téléphone. Va dans Réglages › Notifications › Planning pour les autoriser.',unsupported:'Ce navigateur ne gère pas les notifications.',
    'ios-install':'Sur iPhone, ajoute d\'abord l\'appli à l\'écran d\'accueil (Partager › Sur l\'écran d\'accueil), puis ouvre-la depuis l\'icône.'}[st];
  return `<div class="sheet pushsheet" role="dialog" aria-modal="true" aria-label="Notifications"><div><h3>🔔 Notifications</h3><div class="sub">${txt}</div>
    ${st==='on'?`<label class="selftoo"><input type="checkbox" id="push-self" ${S.push.selfToo?'checked':''}> Recevoir aussi mes propres modifications</label>`:''}</div>
    <div class="bar">${st==='on'?'<button class="btn small primary" id="push-test">Envoyer un test</button><button class="btn small" id="push-off">Désactiver</button>':st==='off'?'<button class="btn small primary" id="push-on">Activer</button>':''}<button class="btn small ghost" data-x="close">Fermer</button></div></div></div>`;
}
// Petite cloche en haut de Mon espace : ouvre les réglages des notifications.
function pushBellHtml(){const st=S.push.state;if(st==='?'){pushState().then(()=>{if(S.view==='me')render()})}
  const on=st==='on';return `<button type="button" class="bell ${on?'on':''}" id="push-bell" title="Notifications" aria-label="Notifications ${on?'activées':'désactivées'}"><svg viewBox="0 0 24 24" width="20" height="20" fill="${on?'currentColor':'none'}" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M18 8a6 6 0 0 0-12 0c0 7-3 9-3 9h18s-3-2-3-9"/><path d="M13.7 21a2 2 0 0 1-3.4 0"/></svg>${on?'':'<i></i>'}</button>`}
function openPushSheet(){const m=$('#modal');m.innerHTML=pushCardHtml();m.hidden=false;m.querySelector('[data-x="close"]').onclick=closeSheet;bindPushCard()}
function bindPushBell(){const b=$('#push-bell');if(b)b.onclick=openPushSheet}
function bindPushCard(){const a=$('#push-on');if(a)a.onclick=enablePush;const b=$('#push-off');if(b)b.onclick=disablePush;
  const sf=$('#push-self');if(sf)sf.onchange=async()=>{S.push.selfToo=sf.checked;try{await DB.doc('push/'+S.uid).update({selfToo:sf.checked});toast(sf.checked?'Tu recevras aussi tes propres modifications':'Tes propres modifications ne t\'envoient plus de notification')}catch(e){console.error(e);toast('Échec, réessaie')}};
  const t=$('#push-test');if(t)t.onclick=async()=>{t.disabled=true;
    // Ré-enregistre l'abonnement de cet appareil (au cas où il aurait changé), puis s'envoie une notification.
    try{const reg=await navigator.serviceWorker.getRegistration('/');const sub=reg&&await reg.pushManager.getSubscription();if(sub)await saveSub(sub)}catch(e){console.error(e)}
    const r=await sendPush({kind:'test',title:'Test ✅',body:'Les notifications fonctionnent sur cet appareil.',url:'/#me',tag:'test'},true);
    t.disabled=false;toast(r&&r.ok?(r.sent?'Notification envoyée ('+r.sent+' appareil'+(r.sent>1?'s':'')+')':'Aucun appareil trouvé : désactive puis réactive les notifications'):'Échec : '+((r&&r.error)||'serveur injoignable'))}}
// Envoi : passe par le petit service Cloudflare (/api/notify), qui vérifie qui envoie.
async function sendPush(payload,wait){
  try{const u=auth.currentUser;if(!u)return;const tok=await u.getIdToken();
    const r=await fetch('/api/notify',{method:'POST',keepalive:true,headers:{'Content-Type':'application/json',Authorization:'Bearer '+tok},body:JSON.stringify(payload)});
    const txt=await r.text();let j={};try{j=JSON.parse(txt)}catch(e){}
    if(!r.ok)console.warn('notification non envoyée',r.status,txt);
    return r.ok?{ok:true,...j}:{ok:false,error:txt.slice(0,120)||('erreur '+r.status)};
  }catch(e){console.warn('notification non envoyée',e);return {ok:false,error:String(e)}}
}
const plain=h=>String(h).replace(/<[^>]+>/g,'').replace(/\s+/g,' ').trim();
// Réponse à une demande → la personne (et, pour un échange accepté, son ou sa collègue)
const _saveDecision=saveDecision;
saveDecision=function(x,d){const r=_saveDecision(x,d);
  const lab=plain(reqLabel(x));const ok=d.status==='ok';
  sendPush({kind:'decision',uids:[x.uid],title:ok?'Demande acceptée ✅':'Demande refusée',body:lab+(d.comment?' · '+d.comment:''),url:'/#me',tag:'dec-'+x.id});
  if(ok&&x.type==='XCH'&&x.with)sendPush({kind:'decision',pids:[x.with],title:'Ton planning change',body:'Échange accepté avec '+x.pname+' · '+DAYN[dow(x.from)]+' '+fmtDay(x.from)+' : '+x.mine,url:'/#planning',tag:'xch-'+x.id});
  return r};
// Nouvelle demande → le management
const _saveMine=saveMine;
saveMine=async function(data){const before=new Set(((S.mine&&S.mine.items)||[]).map(i=>i.id));const r=await _saveMine(data);
  if(r){const me=allRows().find(z=>z.id===myPid());for(const it of (data.items||[]).filter(i=>!before.has(i.id)))sendPush({kind:'newreq',body:(me?me.name:'')+' · '+plain(reqLabel({...it,pid:myPid()}))})}
  return r};
// Publication du prévisionnel → toute l'équipe
const _publishDraft=publishDraft;
publishDraft=async function(until){const r=await _publishDraft(until);
  sendPush({kind:'published',title:'Planning publié',body:'Le planning est à jour jusqu\'au '+fmtDay(until||S._cfg.end)+' '+String(until||S._cfg.end).slice(0,4)+'.',url:'/#planning',tag:'pub'});return r};
// Modification directe d'un shift dans le planning publié → la personne concernée (regroupé)
S._shiftQ={};let _shiftT=null;
function flushShifts(){const q=S._shiftQ;S._shiftQ={};_shiftT=null;
  const lab=c=>c?chipText(c):'vide';
  for(const pid in q){const days=Object.keys(q[pid]).filter(d=>(q[pid][d]||'')!==(codeOf(pid,d)||'')).sort();if(!days.length)continue;
    const txt=days.slice(0,4).map(d=>DAYN[dow(d)]+' '+fmtDay(d)+' : '+lab(q[pid][d])+' → '+lab(codeOf(pid,d))).join(' · ')+(days.length>4?' …':'');
    sendPush({kind:'shift',pids:[pid],title:'Ton planning a changé',body:txt,url:'/#planning',tag:'shift-'+pid})}}
addEventListener('visibilitychange',()=>{if(document.visibilityState==='hidden'&&_shiftT){clearTimeout(_shiftT);flushShifts()}});
const _acceptReq=acceptReq;
acceptReq=async function(x){S._noShiftPush=true;try{return await _acceptReq(x)}finally{S._noShiftPush=false}};
const _saveCells=saveCells;
saveCells=function(patch){
  // On garde le shift d'avant (le premier, si la case est modifiée plusieurs fois) pour écrire « avant → après ».
  const track=S.canEdit&&S.mode!=='draft'&&!S._noShiftPush;
  if(track)for(const pid in patch){if(allRows().find(z=>z.id===pid&&z.dir))continue;const q=S._shiftQ[pid]=S._shiftQ[pid]||{};
    for(const d of Object.keys(patch[pid]))if(d>=todayStr()&&!(d in q))q[d]=codeOf(pid,d)||'';if(!Object.keys(q).length)delete S._shiftQ[pid]}
  const r=_saveCells(patch);
  if(track){clearTimeout(_shiftT);_shiftT=setTimeout(flushShifts,20000)}
  return r};
// Ouvre le bon onglet depuis une notification
addEventListener('hashchange',()=>{const v=location.hash.slice(1);if(['planning','me','stats','req','admin','draft'].includes(v)&&S.view!==v){S.view=v;render()}});
