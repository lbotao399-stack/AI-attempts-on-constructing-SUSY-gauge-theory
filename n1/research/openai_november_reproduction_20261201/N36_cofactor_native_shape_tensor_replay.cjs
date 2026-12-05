// Native N36 full frozen-row Wilson-score derivative; independently marked exponential moment replay.
// Standalone Node replay: heavy N36 two-pulse native signed Ward rows.
const N=36,S=10n**80n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const lo=(a,b)=>iv(fd(BigInt(a)*S,BigInt(b)),cd(BigInt(a)*S,BigInt(b))),add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),neg=a=>iv(-a[1],-a[0]),sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{const p=a[0]*b[0],q=a[0]*b[1],r=a[1]*b[0],t=a[1]*b[1],m0=p<q?p:q,m1=r<t?r:t,M0=p>q?p:q,M1=r>t?r:t;return iv(fd(m0<m1?m0:m1,S),cd(M0>M1?M0:M1,S));};
const sc=(a,k)=>{k=BigInt(k);return k>=0n?iv(k*a[0],k*a[1]):iv(k*a[1],k*a[0])};
const ldiv=(a,k)=>iv(fd(a[0],BigInt(k)),cd(a[1],BigInt(k)));
const div=(a,b)=>{if(b[0]<=0n)throw Error('nonpositive physical Fourier denominator');let q=a.flatMap(x=>b.map(y=>lo(x,y)));return iv(min(q.map(x=>x[0])),max(q.map(x=>x[1])))};
function atan(q){let a=cn(0);for(let j=0;j<96;j++)a=add(a,lo((-1n)**BigInt(j),(2n*BigInt(j)+1n)*(BigInt(q)**BigInt(2*j+1))));return add(a,unit)}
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
const tset=Array.from({length:27},(_,j)=>j-13),xset=[-1,0,1];
let kern=Object.fromEntries(tset.flatMap(t=>xset.map(x=>[[t,x],Array.from({length:4},zero)])));
let neutral=Object.fromEntries([11,12,13].map(t=>[t,Array.from({length:5},zero)]));
const nodes=Array.from({length:19},(_,n)=>[Cs(2*n),Sn(2*n),n===0||n===18?1:2]);
for(const [c1,s1,w1] of nodes)for(const [c2,s2,w2] of nodes)for(const [c3,s3,w3] of nodes){
 const s12=mul(s1,s1), st=add(mul(s2,s2),mul(s3,s3)), w=sub(lo(7n,2n),add(add(c1,c2),c3)), ww=add(add(add(mul(w,w),cn(1)),s12),st);
 const z=sqrt(sub(mul(ww,ww),sc(mul(w,w),4)));
 const r=div(sc(w,2),add(ww,z));
 const denominator=mul(z,add(cn(1),pow(r,36)));
 const H=(t)=> {let n=Math.floor(t/36);let k=t-n*36; return sc(div(sub(pow(r,k),pow(r,36-k)),denominator),n%2?-1:1)};
 const wt=w1*w2*w3;
 for(const t of tset){
  const y=H(t),up=H(t+1),dn=H(t-1);
  const a=sub(mul(w,y),ldiv(add(up,dn),2)),b=ldiv(sub(dn,up),2),f=mul(s12,y);
  for(const x of xset){let k=kern[[t,x]];const cos=x===0?cn(1):c1;
   k[0]=add(k[0],sc(mul(add(a,b),cos),wt));
   k[1]=add(k[1],sc(mul(sub(a,b),cos),wt));
   k[2]=add(k[2],sc(f,x*wt)); k[3]=add(k[3],sc(mul(mul(st,y),cos),wt));
  }
  if(t>=11){const np=sc(add(cn(1),c1),2), mr=mul(np,st);
   for(const [i,v] of [mul(sub(a,b),np),mul(add(a,b),mr),mul(sub(a,b),mr),mul(add(a,b),np),mul(y,mr)].entries())neutral[t][i]=add(neutral[t][i],sc(v,wt));
  }
 }
}

const site=[[0,0],[0,1],[11,0],[11,1],[5,0],[5,1],[6,0],[6,1]];
const inv=(a,b)=>{const [t,x]=a,[s,y]=b; const [gp,gm,g1]=kern[[t-s,x-y]].map(e=>ldiv(e,36**3));return [[gp,g1],[g1,gm]]};
const dim=48;
const I=i=>[Math.floor(i/6),Math.floor(i/3)%2,i%3];
const delta=lo(1n,10n**17n)[1];
const vctr=lo(40n,401n);
const field=(a,b,box=true)=>[a,b].map(x=>[0,1,2].map(j=>{const base=x===j?vctr:zero();return box?[base[0]-delta,base[1]+delta]:base;}));
const sqnorm=p=>p.map(x=>mul(x,x)).reduce(add);
const prep=p=>{let ss=sub(cn(1),sqnorm(p)); if(ss[0]<0n)ss[0]=0n;return {p,r:sqnorm(p),s:sqrt(ss)};};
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


const has=(t,mag,pulses)=>{
 const mod=t=>((t%36)+36)%36;
 return pulses.filter(p=>mag?mod(t)===p:mod(t+1)===p||mod(t-1)===p);
};
for(const lag of [11,12,13])for(let t=0;t<36;t++)for(let a=0;a<2;a++)for(let b=0;b<2;b++){
 const from=has(t,a,[0,5,6,11]),to=has(t+lag,b,[0,5,6,11]);
 for(const p of from)for(const q of to)if(p===5||q===5||p===6||q===6)throw Error('source support sees spectator');
}

const one=cn(1), z=zero(), b=lo(399n,401n), a=lo(40n,401n);
const fv=[a,z,z],sv=[z,a,z], plus=x=>x.reduce(add,zero());
function read(x,u,spec5,spec6){
 const axes=[prep(u),prep(fv),prep(spec5),prep(spec6)], color=sum(3,k=>mul(u[k],fv[k]));
 const M=Array.from({length:dim},(_,i)=>{const [av,h,c]=I(i);return Array.from({length:dim},(_,j)=>{const [bv,w,d]=I(j);return add(cn(i===j?1:0),tv(axes,0,site[av],h,c,bv,w,d));});});
 const rhs=cases.flatMap(([lag,r,s,L,R,sgn])=>[0,1].map(j=>Array.from({length:dim},(_,i)=>{
    const [av,w,c]=I(i),v=R?j:1-j;
    return mul(u[c],sum(2,y=>R?sc(transverse(site[av],[r,y]),w===1-v?-2:0):sc(inv(site[av],[r,y])[w][v],j?-1:1)));
 })));
 let det=one;
 for(let i=0;i<dim;i++){
   if(M[i][i][0]<S/10n)throw Error('unsafe pivot');
   det=mul(det,M[i][i]);
   const irec=div(one,M[i][i]);
   for(let j=i+1;j<dim;j++){
      const f=mul(neg(M[j][i]),irec);if(f[0]===0n&&f[1]===0n)continue;
      for(let k=i+1;k<dim;k++)M[j][k]=add(M[j][k],mul(f,M[i][k]));
      for(let r=0;r<rhs.length;r++)rhs[r][j]=add(rhs[r][j],mul(f,rhs[r][i]));
   }
 }
 for(let k=dim-1;k>=0;k--){let irec=div(one,M[k][k]);for(let r=0;r<rhs.length;r++)rhs[r][k]=mul(sub(rhs[r][k],sum(dim-k-1,j=>mul(rhs[r][j+k+1],M[k][j+k+1]))),irec);}
 const fac=ldiv(mul(x,b),8*36*(36**3)), vf=mul(det,fac);
 const rows=Object.fromEntries([11,12,13].map(t=>[t,[0,1].map(()=>kinds.map(zero))]));
 cases.forEach(([lag,r,s,L,R,sgn],i)=>[0,1].forEach(u=>{
   let sig=u===0?1:-1,nu=neutral[lag];
   const free=mul(color,ldiv(L===R?sc(nu[L?(u===0?1:2):(u===0?0:3)],L?4:1):sc(nu[4],2*sig*(L?1:-1)),36**3));
   const v=L?u:1-u;
   const corr=sc(sum(2,x=>sum(dim,j=>{const [b,w,d]=I(j);return mul(sum(3,k=>mul(fv[k],tv(axes,L,[s,x],v,k,b,w,d))),rhs[2*i+u][j]);})),L?1:sig);
   rows[lag][u][2*L+R]=add(rows[lag][u][2*L+R],sc(mul(sub(free,corr),vf),sgn));
 }));
 const ef=(t,u)=>add(...rows[t][u].slice(0,2)), bf=(t,u)=>add(...rows[t][u].slice(2));
 return [...[0,1].map(u=>ldiv(sub(ef(13,u),ef(11,u)),2)),...[0,1].map(u=>ldiv(sub(sub(bf(13,u),ef(13,u)),sub(bf(11,u),ef(11,u))),2)),...rows[12].map(plus),det];
}


const IA=["11.293874099427762","-4.064248681055289","-15.971983944057193","11.389496680266133","4.734476815545967","-4.687208005020645"];
function dec0(s){let sg=s[0]==="-"?-1n:1n;if(sg<0n)s=s.slice(1);let [a,b=""]=s.split(".");return sc(lo(BigInt((a||"0")+b),10n**BigInt(b.length)),sg)}
const ii=IA.map(s=>add(dec0(s),iv(-S/10n**12n,S/10n**12n))), vac=[dec0(".978283")[0],dec0(".978284")[1]];
const [i0,i1,i2,i3,i4,i5]=ii;
const qp=sc(sub(mul(i1,i2),mul(i0,i3)),2), qd=sc(neg(add(mul(i4,i1),mul(i5,i0))),2);
function gp(f){
 let z=f.slice(0,6).map(x=>sc(x,10n**15n));
 let p=sc(add(sub(add(mul(i2,z[1]),mul(i1,z[2])),mul(i3,z[0])),neg(mul(i0,z[3]))),2);
 let d=sc(neg(add(add(mul(i4,z[1]),mul(i1,z[4])),add(mul(i5,z[0]),mul(i0,z[5])))),2);
 return [sub(p,div(sc(mul(qp,f[6]),2),vac)),sub(d,div(sc(mul(qd,f[6]),2),vac))];
}

const idx=[];for(let d=0;d<=4;d++)for(let i=0;i<=d;i++)for(let j=0;j<=d-i;j++)idx.push([i,j,d-i-j]);
const d0=a=>a.reduce((p,q)=>p+q,0), dn=idx.length, nb=Array.from({length:17},(_,n)=>Array.from({length:n+1},(_,k)=>{let v=1n;for(let j=1;j<=k;j++)v=v*BigInt(n-j+1)/BigInt(j);return v}));
function pp(x){return x.reduce(add,zero())}
function pa(x,y){return Array.from({length:Math.max(x.length,y.length)},(_,i)=>add(x[i]||z,y[i]||z))}
function ps(x,y){return pa(x,y.map(neg))}
function pm(x,y){return Array.from({length:x.length+y.length-1},(_,i)=>pp(x.map((v,j)=>i>=j&&i-j<y.length?mul(v,y[i-j]):z)))}
const pcl=(p,k)=>p.map(x=>mul(x,k)), pl=(p,k)=>p.map(x=>ldiv(x,k));
function pPow(x,n){let q=[one];for(let i=0;i<n;i++)q=pm(q,x);return q}
const Dbase=[[one]];
for(let j=0;j<4;j++)Dbase.push(pl(pm(Dbase[j],[cn(-j),cn(16)]),j+1));
function con(x,y){return pp(x.map((v,i)=>mul(v,y[i])))}
const Dmat=idx.map(m=>idx.map(i=>pp(idx.map(k=>{
 if(k.some((v,j)=>v<i[j]||v<m[j]))return z;
 let c=(d0(k)-d0(i))%2?-1n:1n;for(let j=0;j<3;j++)c*=nb[k[j]][i[j]];
 return sc(m.reduce((a,v,j)=>mul(a,Dbase[k[j]][v]),one),c);
}))));
const qnodes=idx.map(v=>{let zz=v.map(x=>lo(x,16)),h=add(one,sqnorm(zz)),s=div(one,sqrt(h));return [zz.map(x=>mul(x,s)),mul(h,h)]});
const dat=[];
for(let i=0;i<dn;i++){
 let cells=[];
 for(let j=0;j<dn;j++){const [x,aa]=qnodes[i],[y,bb]=qnodes[j],w=mul(aa,bb);cells.push(read(lo(399,401),fv,x,y).map(v=>mul(v,w)));}
 dat.push(cells);
 if(i%8===0)console.log({progress:i});
}
const tr=A=>A.map((_,i)=>A.map(r=>r[i]));
const C0=Array.from({length:7},(_,r)=>{
 const temp=tr(dat.map(row=>Dmat.map(d=>con(d,row.map(v=>v[r])))));
 return temp.map(row=>Dmat.map(d=>con(d,row)));
});
console.log({tensor:C0.map(x=>x.map(r=>r.map(t=>t.map(k=>k.toString()))))});
function df(n){let q=1n;for(let i=n;i>0;i-=2)q*=BigInt(i);return q}
const cache={};
function poly(f,r,y){
 const g=[0,0,0,0];for(let j of f)g[j]++;
 const t=y[0], k=y.slice(1).map((n,j)=>n+g[j+1]);
 if(k.some(n=>n%2))return [z];
 const d=d0(k), key=[g[0],r,t,...k].join(",");
 if(cache[key])return cache[key];
 let u=pPow([cn(5),one],g[0]),v=pPow([cn(26),cn(10)],r),w=pPow([one,z,cn(-1)],d/2);
 let x=pm(pm(u,v),w), coeff=lo(k.reduce((q,n)=>q*df(n-1),1n),df(d+1));
 return cache[key]=Array.from({length:t},zero).concat(pcl(x,coeff));
}
const hom=idx.map(a=>[4-d0(a),...a]), word=hom.map(a=>a.flatMap((n,j)=>Array(n).fill(j)));
function evalshape(swap){
const coeff=Array.from({length:7},()=>[[z],[z],[z]]);
for(let i=0;i<dn;i++)for(let j=0;j<dn;j++){
 const f=word[i],h=hom[j], A=poly(f,0,h);
 let SS=[z];for(let p=0;p<4;p++)for(let q=p+1;q<4;q++)if(f[p]===f[q])SS=pa(SS,poly(f.filter((_,k)=>k!==p&&k!==q),1,h));
 let n=0;for(let a of [1,2,3]){const p=[1,2,3].filter(j=>j!==a);if(f[0]===f[a]&&f[p[0]]===f[p[1]])n++}
 const B=ps(pl(SS,3),pcl(A,cn(2))),C=pa(ps(pl(A,5),pl(SS,15)),pcl(poly([],2,h),lo(n,15)));
 for(let r=0;r<7;r++)for(let s=0;s<3;s++)coeff[r][s]=pa(coeff[r][s],pcl([A,B,C][s],(swap?C0[r][j][i]:C0[r][i][j])));
}
function protect(raw){
 let x=raw.slice(0,6).map(p=>pcl(p,cn(10n**15n)));
 let p=pa(pa(pcl(x[1],i2),pcl(x[2],i1)),ps(pcl(x[3],neg(i0)),pcl(x[0],i3)));
 let d=pcl(pa(pa(pcl(x[1],i4),pcl(x[4],i1)),pa(pcl(x[0],i5),pcl(x[5],i0))),cn(-1));
 return [ps(pcl(p,cn(2)),pcl(raw[6],div(sc(qp,2),vac))),ps(pcl(d,cn(2)),pcl(raw[6],div(sc(qd,2),vac)))];
}
const AC=[0,1,2].map(s=>protect(coeff.map(row=>row[s]))), prot=[0,1].map(i=>AC.map(rr=>rr[i]));
const W=prot.map(([A,B,C])=>[pl(pa(pa(A,B),pcl(C,cn(5))),8),pl(ps(pa(pcl(A,cn(9)),pcl(B,cn(3))),pcl(C,cn(15))),16),pl(pcl(pa(ps(A,B),C),cn(5)),16)]);
const ds=x=>x.map(v=>Number(v)/Number(S));
function bern(p,l,r){
 let d=8,p0=Array(9).fill(null).map(()=>zero());
 for(let k=0;k<p.length;k++)for(let j=0;j<=k;j++)p0[j]=add(p0[j],sc(mul(p[k],mul(pow(l,k-j),pow(sub(r,l),j))),nb[k][j]));
 return p0.map((_,j)=>pp(p0.slice(0,j+1).map((x,k)=>mul(x,lo(nb[j][k],nb[d][k])))));
}
function rang(p,steps){let v=[];for(let j=0;j<steps;j++){let l=lo(2*j-steps,steps),r=lo(2*(j+1)-steps,steps);v.push(...bern(p,l,r));}return [min(v.map(x=>x[0])),max(v.map(x=>x[1]))]}
console.log({swap,normalizedNumerators:W.map(a=>a.map(b=>b.map(ds))),ranges:W.map(a=>a.map(p=>ds(rang(p,64)))),fixed:W.map(a=>a.map(b=>b.map(x=>x.map(v=>v.toString()))))});

}
evalshape(false);evalshape(true);
