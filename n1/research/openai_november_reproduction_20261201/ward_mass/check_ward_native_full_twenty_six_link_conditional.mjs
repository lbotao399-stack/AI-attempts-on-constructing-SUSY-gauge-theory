// Standalone Node replay: heavy N36 two-pulse native signed Ward rows.
const N=36,S=10n**72n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const lo=(a,b)=>iv(fd(a*S,b),cd(a*S,b)),add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),neg=a=>iv(-a[1],-a[0]),sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let c=a.flatMap(x=>b.map(y=>x*y));return iv(fd(min(c),S),cd(max(c),S))};
const sc=(a,k)=>{k=BigInt(k);return k>=0n?iv(k*a[0],k*a[1]):iv(k*a[1],k*a[0])};
const ldiv=(a,k)=>iv(fd(a[0],BigInt(k)),cd(a[1],BigInt(k)));
const div=(a,b)=>{if(b[0]<=0n)throw Error('nonpositive physical Fourier denominator');let q=a.flatMap(x=>b.map(y=>lo(x,y)));return iv(min(q.map(x=>x[0])),max(q.map(x=>x[1])))};
function atan(q){let a=cn(0);for(let j=0;j<65;j++)a=add(a,lo((-1n)**BigInt(j),(2n*BigInt(j)+1n)*(BigInt(q)**BigInt(2*j+1))));return add(a,unit)}
const pi=sub(sc(atan(5),16),sc(atan(239),4));
function trigSeries(x,odd){let sum=odd?x:cn(1),u=sum,square=neg(mul(x,x));for(let k=1;k<=65;k++){let a=2*k+odd;u=ldiv(mul(u,square),a*(a-1));sum=add(sum,u)}return add(sum,unit)}
const sg=k=>k<0?-1:1;
function trig(n,odd){n=((n%(2*N))+2*N)%(2*N);let s=1;if(n>N){n=2*N-n;if(odd)s=-s;}if(n>N/2){n=N-n;if(!odd)s=-s;}return sc(trigSeries(ldiv(sc(pi,n),N),odd),s)}
const cs=Array.from({length:2*N},(_,i)=>trig(i,0)),sn=Array.from({length:2*N},(_,i)=>trig(i,1));
const Cs=k=>cs[((k%(2*N))+2*N)%(2*N)],Sn=k=>sn[((k%(2*N))+2*N)%(2*N)];

function isqrt(x){if(x<0n)throw Error("sqrt negative");if(x<2n)return x; let g=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let h=(g+x/g)/2n;if(h>=g)return g;g=h}}
function sqrt(a){let l=isqrt(a[0]*S),h=isqrt(a[1]*S);return iv(l,h+1n)}
const pow=(a,n)=>{let z=cn(1);while(n>0){if(n%2)z=mul(z,a);a=mul(a,a);n=Math.floor(n/2)}return z};
const zero=()=>cn(0);
const tset=Array.from({length:27},(_,i)=>i-13),xset=[-1,0,1];
let kern=Object.fromEntries(tset.flatMap(t=>xset.map(x=>[[t,x],Array.from({length:4},zero)])));
const masks=[0,1,2,3,6,7];const fspar=Object.fromEntries(masks.map(j=>[j,Object.fromEntries(tset.flatMap(t=>xset.map(x=>[[t,x],Array.from({length:4},zero)])))]));
let neutral=Object.fromEntries([11,12,13].map(t=>[t,Array.from({length:5},zero)]));
const nodes=Array.from({length:19},(_,n)=>[Cs(2*n),Sn(2*n),n===0||n===18?1:2]);
for(const [n1,[c1,s1,w1]] of nodes.entries())for(const [n2,[c2,s2,w2]] of nodes.entries())for(const [n3,[c3,s3,w3]] of nodes.entries()){
 const s12=mul(s1,s1), st=add(mul(s2,s2),mul(s3,s3)), w=sub(lo(7n,2n),add(add(c1,c2),c3)), ww=add(add(add(mul(w,w),cn(1)),s12),st);
 const z=sqrt(sub(mul(ww,ww),sc(mul(w,w),4)));
 const r=div(sc(w,2),add(ww,z));
 const denominator=mul(z,add(cn(1),pow(r,36)));
 const H=(t)=> {let n=Math.floor(t/36);let k=t-n*36; return sc(div(sub(pow(r,k),pow(r,36-k)),denominator),n%2?-1:1)};
 const wt=w1*w2*w3, wf=((n2+n3)%2===0?1:-1);
 for(const t of tset){
  const y=H(t),up=H(t+1),dn=H(t-1);
  const a=sub(mul(w,y),ldiv(add(up,dn),2)),b=ldiv(sub(dn,up),2),f=mul(s12,y);
  for(const x of xset){let k=kern[[t,x]];const cos=x===0?cn(1):c1;
   const terms=[sc(mul(add(a,b),cos),wt),sc(mul(sub(a,b),cos),wt),sc(f,x*wt),sc(mul(mul(st,y),cos),wt)];
   for(let j=0;j<4;j++){k[j]=add(k[j],terms[j]);for(const h of masks){const p=(h&1?n1:0)+(h&2?n2:0)+(h&4?n3:0);const v=fspar[h][[t,x]];v[j]=add(v[j],p%2?neg(terms[j]):terms[j]);}}
  }
  if(t>=11&&t<=13){const np=sc(add(cn(1),c1),2), mr=mul(np,st);
   for(const [i,v] of [mul(sub(a,b),np),mul(add(a,b),mr),mul(sub(a,b),mr),mul(add(a,b),np),mul(y,mr)].entries())neutral[t][i]=add(neutral[t][i],sc(v,wt));
  }
 }
}

// N36 Wilson AP: noncommuting color two-pulse chart with full four clover rows.
// Double pulse with axes a0=0 and a11=1, or same-axis calibration.
const site=[[0,0],[0,1],[11,0],[11,1]];
const inv=(a,b)=>{const [t,x]=a,[s,y]=b; const [gp,gm,g1]=kern[[t-s,x-y]].map(e=>ldiv(e,36**3));return [[gp,g1],[g1,gm]]};
const dim=24;
const I=i=>[Math.floor(i/6),Math.floor(i/3)%2,i%3];
const delta=lo(1n,10n**17n)[1];
const vctr=lo(40n,401n);
const field=(a,b,box=true)=>[a,b].map(x=>[0,1,2].map(j=>{const base=x===j?vctr:zero();return box?[base[0]-delta,base[1]+delta]:base;}));
const sqnorm=p=>p.map(x=>mul(x,x)).reduce(add);
const prep=p=>({p,r:sqnorm(p),s:sqrt(sub(cn(1),sqnorm(p)))});
const rot=(u,c,d,v)=>{
 const {p,r,s}=u;
 let m=sc(sub(mul(p[c],p[d]),c===d?r:zero()),2);
 if(c!==d){const a=3-c-d;m=add(m,sc(mul(s,p[a]),(c===(a+2)%3?1:-1)*v*2));}
 return m;
};
const sum=(n,f)=>Array.from({length:n},(_,i)=>f(i)).reduce(add,zero());
const transverse=(a,b)=>{const [t,x]=a,[s,y]=b;return ldiv(kern[[t-s,x-y]][3],36**3);};
const tv=(axes,mag,i,u,c,j,w,d)=>{
 const b=j^1;
 const row=mag?Array.from({length:2},(_,z)=>sc(transverse(i,site[b]),z===1-u?2:0)):inv(i,site[b])[u];
 return mul(neg(ldiv(sum(2,z=>sc(row[z],z===w?1:j%2?-1:1)),2)),rot(axes[j>>1],c,d,j%2?1:-1));
};

const cases=[
 [11,-1,10,0,0,1],[11,1,12,0,0,1],[11,0,11,1,1,1],
 [12,0,12,0,1,-1],[12,-1,11,1,0,1],
 [13,-1,12,0,0,-1]
];
const kinds=["EE","EB","BE","BB"];
function solve(vectors){const axes=vectors.map(prep);const color=vectors[0].map((x,i)=>mul(x,vectors[1][i])).reduce(add);
  const mat=Array.from({length:dim},(_,i)=>Array.from({length:dim},(_,j)=>{
    const [a,u,c]=I(i),[b,w,d]=I(j);
    return add(cn(i===j?1:0),tv(axes,0,site[a],u,c,b,w,d));
  }));
  const rhs=cases.flatMap(([lag,r,s,L,R,sgn])=>[0,1].map(u=>Array.from({length:dim},(_,i)=>{
    const [a,w,c]=I(i),v=R?u:1-u;
    return mul(vectors[0][c],sum(2,y=>R?sc(transverse(site[a],[r,y]),w===1-v?-2:0):sc(inv(site[a],[r,y])[w][v],u?-1:1)));
  })));
  let det=cn(1);
  for(let i=0;i<dim;i++){
    const pivot=mat[i][i];if(pivot[0]<S/10n)throw Error('unsafe pivot '+pivot);
    det=mul(det,pivot);
    for(let j=i+1;j<dim;j++){
      const f=div(neg(mat[j][i]),pivot);
      for(let k=i+1;k<dim;k++)mat[j][k]=add(mat[j][k],mul(f,mat[i][k]));
      for(let r=0;r<rhs.length;r++)rhs[r][j]=add(rhs[r][j],mul(f,rhs[r][i]));
    }
  }
  for(let k=dim-1;k>=0;k--)for(let r=0;r<rhs.length;r++)rhs[r][k]=div(sub(rhs[r][k],sum(dim-k-1,j=>mul(rhs[r][j+k+1],mat[k][j+k+1]))),mat[k][k]);
  const fac=ldiv(cn(1),8*36*(36**3));
  const rows=Object.fromEntries([11,12,13].map(t=>[t,[0,1].map(()=>kinds.map(zero))]));
  cases.forEach(([lag,r,s,L,R,sgn],i)=>[0,1].forEach(u=>{
   let free=zero(),sig=u===0?1:-1, nu=neutral[lag];
   {
    free=mul(color,ldiv(L===R?sc(nu[L?(u===0?1:2):(u===0?0:3)],L?4:1):sc(nu[4],2*sig*(L?1:-1)),36**3));
   }
   const v=L?u:1-u;
   const corr=sc(sum(2,x=>sum(dim,j=>{const [b,w,d]=I(j);return mul(sum(3,k=>mul(vectors[1][k],tv(axes,L,[s,x],v,k,b,w,d))),rhs[2*i+u][j]);})),L?1:sig);
   rows[lag][u][2*L+R]=add(rows[lag][u][2*L+R],sc(mul(mul(sub(free,corr),fac),det),sgn));
  }));
  const fs=(t,u)=>rows[t][u].reduce(add);
  const ef=(t,u)=>add(...rows[t][u].slice(0,2));
  const bf=(t,u)=>add(...rows[t][u].slice(2));
  const tc=[0,1].map(u=>ldiv(sub(ef(13,u),ef(11,u)),2));
  const sr=[0,1].map(u=>ldiv(sub(sub(bf(13,u),ef(13,u)),sub(bf(11,u),ef(11,u))),2));
  const signP=sub(mul(add(...tc),sub(...sr)),mul(sub(...tc),add(...sr)));
  const center=[fs(12,0),fs(12,1)];
  const dhat=sub(mul(sub(...center),sub(...tc)),mul(add(...center),add(...tc)));
  return {det,rows,tc,sr,signP,dhat,center};
}

const mod=(j,n=36)=>((j%n)+n)%n;
const mark=(o,mag)=>{
 o=mod(o);
 if(o===0||o===11)return mag?[o,1]:null;
 if(mag)return null;
 if(o===35||o===10)return [mod(o+1),1];
 if(o===1||o===12)return [mod(o-1),-1];
 return null;
};
for(const lag of [11,12,13]){
 let exact=[],desired=cases.filter(x=>x[0]===lag).map(([j,r,s,L,R,k])=>[mod(r),mod(s),L,R,k]);
 for(let o=0;o<N;o++)for(const L of [0,1])for(const R of [0,1]){
 const x=mark(o,R),y=mark(o+lag,L);
 if(x&&y){
 if(x[0]!==0||y[0]!==11)throw Error("a different pulse order was omitted");
 exact.push([mod(o),mod(o+lag),L,R,x[1]*y[1]]);
 }
 }
 if(JSON.stringify(exact.sort())!==JSON.stringify(desired.sort()))throw Error("incomplete original clover origin list");
}
// Independent complex Clifford words: each gamma bit squares to +1.
function gm([a,i,s],[b,j,t]){
 let E=i+j, parity=0;
 for(let k=0;k<4;k++)if(a&(1<<k))for(let l=0;l<k;l++)if(b&(1<<l))parity^=1;
 return [a^b,E%2,s*t*(parity?-1:1)*(E%4>=2?-1:1)];
}
const g=(k)=>[1<<k,0,1], sigma=(k)=>[0,0,k], imag=(k)=>[0,1,k];
const eq=(a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error("native Clifford sign");};
const E=gm(g(0),g(1)), Ed=gm(sigma(-1),E);
for(const k of [2,3]){
 const L=gm(imag(2),gm(g(1),g(k))), G=gm(imag(-1),g(k));
 eq(gm(L,G),gm(sigma(2),g(1)));
 eq(gm(G,L),gm(sigma(-2),g(1)));
 eq(gm(E,gm(G,L)),gm(sigma(-2),g(0)));
 eq(gm(gm(L,G),Ed),gm(sigma(2),g(0)));
}

// Each slot uses its own independent variable chart coordinates. Pair symmetrization
// is essential because one ordered P cross term is positive.
const p=(a,b)=>sub(mul(add(...a.tc),sub(...b.sr)),mul(sub(...a.tc),add(...b.sr)));
const dd=(a,b)=>sub(mul(sub(...a.center),sub(...b.tc)),mul(add(...a.center),add(...b.tc)));
const serialize=(x)=>JSON.stringify(x,(_,v)=>typeof v==='bigint'?v.toString():v);
const f0=solve(field(0,0,false)), f1=solve(field(0,1,false));
if(!(f0.signP[1]<0n&&f1.signP[1]<0n&&f0.dhat[0]>0n&&f1.dhat[0]>0n))throw Error("center regression signs");
for(const [f,pa,da] of [[f0,-134096112878446788379994745265337960168374020n,152058123178788043443469485092064713326716923n],[f1,-3669942330448281287n,4222274373376183257n]])for(const [iv,x] of [[f.signP,pa],[f.dhat,da]])if(!(iv[0]-4n<=x&&x<=iv[1]+4n))throw Error('exact center regression');



const one=cn(1);
const prod=a=>a.reduce(mul,one), plus=a=>a.reduce(add,zero());
const gen=(n,f)=>Array.from({length:n},(_,i)=>f(i));
function logatanh(x){let z=zero(),term=x;for(let k=0;k<90;k++){z=add(z,ldiv(term,2*k+1));term=mul(term,mul(x,x));}return add(sc(z,2),iv(0n,4n));}
const lambda=sc(add(logatanh(lo(1n,5n)),sc(logatanh(lo(1n,3n)),2)),48);
if(lambda[1]>=87n*S)throw Error('unexpected lambda');
const n=320, expTerms=[one];
for(let k=1;k<=n+1;k++)expTerms.push(ldiv(mul(expTerms.at(-1),lambda),k));
const tail=2n*expTerms[n+1][1], expLambda=add(plus(expTerms.slice(0,n+1)),iv(0n,tail));
const exsh=div(one,expLambda);
const J=[one];for(let n=0;n<170;n++)J.push(ldiv(sc(J.at(-1),2*n+1),2*(n+2)));
const m=(p)=>mul(exsh,add(plus(expTerms.slice(0,n+1).flatMap((t,i)=>(i+p)%2?[]:[mul(t,J[(i+p)/2])])),iv(0n,tail)));
const mom=gen(5,j=>m(2*j+1)), z1=m(0), z2=mul(z1,z1);
const tm=gen(4,i=>sub(mom[i],mom[i+1]));
const de=sub(mul(tm[0],tm[2]),mul(tm[1],tm[1]));
const a=div(sub(mul(tm[1],tm[2]),mul(tm[0],tm[3])),de);
const b=div(sub(mul(tm[1],tm[3]),mul(tm[2],tm[2])),de);
const ds=sqrt(sub(mul(a,a),sc(b,4))),x=[ldiv(sub(neg(a),ds),2),ldiv(add(neg(a),ds),2)];
const gap=sub(x[1],x[0]),rw=[div(sub(mul(x[1],tm[0]),tm[1]),gap),div(sub(tm[1],mul(x[0],tm[0])),gap)];
if(x[0][0]<=0n||x[1][1]>=S||rw.some(w=>w[0]<=0n)) throw Error('Gaussian radial validation');
const overlap=(a,b)=>{if(a[0]>b[1]||b[0]>a[1])throw Error('moment mismatch')};
for(let j=0;j<=3;j++)overlap(tm[j],plus(rw.map((w,i)=>mul(w,pow(x[i],j)))));
const h=sqrt(cn(70));
const u0=sqrt(ldiv(sub(cn(35),sc(h,2)),63)),u1=sqrt(ldiv(add(cn(35),sc(h,2)),63));
const w0=ldiv(add(cn(322),sc(h,13)),1800),w1=ldiv(sub(cn(322),sc(h,13)),1800);
const ang=[neg(u1),neg(u0),zero(),u0,u1],aw=[w1,w0,lo(64n,225n),w0,w1];
for(let j=0;j<=9;j++)overlap(j%2?zero():lo(1n,BigInt(j+1)),plus(aw.map((w,i)=>mul(w,pow(ang[i],j)))));
const s=x.map(sqrt),r=x.map(v=>sqrt(sub(one,v)));
let marks=gen(6,zero);
for(let i=0;i<2;i++)for(let j=0;j<2;j++){
 const a0=[r[i],zero(),zero()];
 const an=gen(6,zero);
 for(let k=0;k<5;k++){
  const u=ang[k],v=sqrt(sub(one,mul(u,u)));
  const f=solve([a0,[mul(r[j],u),mul(r[j],v),zero()]]);
  [...f.tc,...f.sr,...f.center].forEach((t,i)=>an[i]=add(an[i],mul(t,aw[k])));
 }
 const wt=div(mul(rw[i],rw[j]),prod([s[i],s[j],sub(one,x[i]),sub(one,x[j])]));
 for(let c=0;c<6;c++) marks[c]=add(marks[c],mul(wt,an[c]));
}
const mr={tc:marks.slice(0,2),sr:marks.slice(2,4),center:marks.slice(4,6)};
const P=p(mr,mr), D=dd(mr,mr);
const normalized=[div(P,mul(z2,z2)),div(D,mul(z2,z2))];
if(P[0]<-10244410365n||P[1]>-10244410363n||D[0]<10657459501n||D[1]>10657459503n)throw Error('whole-fiber signs failed');
if(normalized[0][0]<-10410495412n*10n**12n||normalized[0][1]>-10410495409n*10n**12n||normalized[1][0]<10830241007n*10n**12n||normalized[1][1]>10830241010n*10n**12n)throw Error('normalized reference window failed');
const EN_r2=div(sub(m(0),m(2)),m(0));
const leq=(x,y,msg)=>{if(x[1]>y[0])throw Error(msg+' '+serialize([x,y]));};
const absI=x=>iv(0n,max(x.map(v=>v<0n?-v:v)));
const normOK=(mat,bound,label)=>{
 const rm=max(mat.map(row=>plus(row.map(absI))[1]));
 const cm=max(mat[0].map((_,j)=>plus(mat.map(row=>absI(row[j])))[1]));
 leq(mul(iv(rm),iv(cm)),mul(bound,bound),label);
};
const stm=(ss,rr)=>ss.flatMap(a=>[0,1].map(s=>rr.flatMap(b=>inv(a,b)[s])));
const aBound=lo(318n,1000n), vBound=cn(2), timeBound=lo(1n,10000n);
normOK(stm(site,site),aBound,'T_A');
normOK(stm(site.slice(0,2),site.slice(0,2)),aBound,'T_E');
const cross=stm(site,site).map((r,i)=>r.map((v,j)=>((i>>2)===(j>>2)?zero():v)));
normOK(cross,timeBound,'cross active time');
const local=inv([0,-1],[0,0])[0], dloc=add(local[0],local[1]);
leq(lo(-32n,1000n),iv(dloc[0]),'isolated d low');
leq(iv(dloc[1]),lo(-31n,1000n),'isolated d high');
const normByRank=pow(add(one,div(mul(vBound,timeBound),sub(one,mul(vBound,aBound)))),8);
const detA=lo(101n,100n);
leq(normByRank,detA,'det bound');

const signal=(a,b)=>{const [t,x,h=0]=a,[s,y,g=0]=b;let mod=h^g;if(mod===4||mod===5)mod-=2;return fspar[mod][[t-s,x-y]].map(e=>ldiv(e,36**3));};
const farinv=(a,b)=>{const [gp,gm,g1]=signal(a,b);return [[gp,g1],[g1,gm]];};
const Ftran=(a,b)=>signal(a,b)[3];
const fs=(ss,rr)=>ss.flatMap(a=>[0,1].map(s=>rr.flatMap(b=>farinv(a,b)[s])));
const sqmat=mat=>sqrt(plus(mat.flat().map(x=>pow(absI(x),2))));
const lBound=lo(37n,100n);
const free=lo(1n,1000n);
for(const row of Object.values(neutral))for(const x of row)leq(absI(ldiv(sc(x,4),36**3)),free,'direct source green');
leq(EN_r2,lo(4n,100n),'Wilson average radius²');
const wa=div(vBound,sub(one,mul(vBound,aBound)));
function examine(times){
 const B=[3,5,6,7].flatMap(h=>times.flatMap(t=>[[t,0,h],[t,1,h]]));
 const supp=new Set([35,0,1,10,11,12]);
 const es=new Set(times.flatMap(t=>[t-1,t,t+1]));
 for(const t of es)supp.add(t);
 for(const lag of [11,12,13])for(let t=0;t<36;t++){const s=(t+lag)%36;if(supp.has(t)&&supp.has(s)&&(es.has(t)||es.has(s)))throw Error('new exterior clover support');}
 const mat=fs(B,B);
 const gram=mat[0].map((_,i)=>mat[0].map((_,j)=>plus(mat.map(row=>mul(row[i],row[j])))));
 const matNorm=sqrt(iv(max(gram.map(row=>plus(row.map(absI))[1]))));
 leq(matNorm,lo(354n,1000n),'far strip selected AP Green');
 const cAE=sqmat(fs(site,B)),cEA=sqmat(fs(B,site));
 leq(cAE,lo(9781n,10n**14n),'aggregate AE crossing');leq(cEA,lo(9781n,10n**14n),'aggregate EA crossing');
 const wb0=div(vBound,sub(one,mul(vBound,matNorm)));
 const db=mul(mul(cAE,cEA),wa);
 const wb1=div(vBound,sub(one,mul(vBound,add(matNorm,db))));
 const zeta=mul(db,wb0),rho=sc(zeta,3),eta=div(rho,sub(one,rho));
 const dif=zeros();
 for(const [lag,r,s,L,R,sgn] of cases)for(const u of [0,1]){
 const vi=L?u:1-u, vj=R?u:1-u;
 const make=(ss,tr,ginv)=>[
 ss.flatMap(p=>[0,1].map(z=>sum(2,y=>L?sc(tr([s,y],p),z===1-vi?2:0):ginv([s,y],p)[vi][z]))),
 ss.flatMap(p=>[0,1].map(z=>sum(2,y=>R?sc(tr(p,[r,y]),z===1-vj?-2:0):ginv(p,[r,y])[z][vj])))
 ].map(v=>sqmat([v]));
 const [la,ra]=make(site,transverse,inv),[lb,rb]=make(B,Ftran,farinv);
 const dressedL=add(lb,mul(mul(la,wa),cAE)), dressedR=add(rb,mul(mul(ra,wa),cEA));
 const dg=mul(mul(dressedL,dressedR),wb1);
 const oldG=add(free,mul(mul(la,ra),wa));
 const rowErr=mul(mul(ldiv(detA,8*36**4),EN_r2),add(mul(add(one,eta),dg),mul(eta,oldG)));
 dif[lag][u][L][R]=add(dif[lag][u][L][R],rowErr);
 }
 const fold=(lag,u,fun)=>plus(dif[lag][u].flatMap((rs,L)=>rs.flatMap((v,R)=>fun(L,R)?[v]:[])));
 const dt=gen(2,u=>ldiv(add(fold(11,u,L=>L===0),fold(13,u,L=>L===0)),2));
 const ds=gen(2,u=>ldiv(add(fold(11,u,()=>true),fold(13,u,()=>true)),2));
 const dc=gen(2,u=>fold(12,u,()=>true));
 const errs=[...dt,...ds,...dc];
 for(const e of errs)leq(e,lo(223n,10n**29n),'whole mean component error');
 const band=marks.map((v,i)=>{const a=div(v,z2),h=errs[i][1];return iv(a[0]-h,a[1]+h);});
 const fallback={tc:band.slice(0,2),sr:band.slice(2,4),center:band.slice(4,6)};
 const PP=sc(sub(mul(fallback.tc[1],fallback.sr[0]),mul(fallback.tc[0],fallback.sr[1])),2);
 const DD=sc(add(mul(fallback.center[0],fallback.tc[1]),mul(fallback.center[1],fallback.tc[0])),-2);
 leq(iv(PP[1]),lo(-94932n,10n**55n),'ordered P upper');
 leq(lo(10084n,10n**54n),iv(DD[0]),'ordered determinant lower');
 console.log(serialize({times,cAE,cEA,matNorm,errs,PP,DD,good:PP[1]<0n&&DD[0]>0n}));
}
const zeros=()=>Object.fromEntries([11,12,13].map(t=>[t,gen(2,()=>gen(2,()=>gen(2,zero))) ]));
const AClocks=[35,0,1,10,11,12], forbidden=new Set([11,12,13,23,24,25]), support=t=>[t-1,t,t+1].map(z=>mod(z));
const cand=gen(36,i=>i).filter(t=>support(t).every(u=>AClocks.every(v=>!forbidden.has(mod(u-v)))));
let best=0,winners=[];
for(let k=0;k<(1<<cand.length);k++){
 const active=cand.filter((_,j)=>((k>>j)&1)!==0);
 if(active.length<best)continue;
 const endpoints=new Set(active.flatMap(support));
 if([...endpoints].some(u=>[...endpoints].some(v=>forbidden.has(mod(u-v)))))continue;
 if(active.length>best){best=active.length;winners=[];}winners.push(active);
}
if(serialize(winners)!=='[[3,4,5,6,7,8]]'||cand.length!==14)throw Error('remote clock support maximality');
examine(winners[0]);
