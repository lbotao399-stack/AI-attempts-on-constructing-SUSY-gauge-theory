// Standalone Node replay: heavy N36 three-pulse native absolute-reference radial covariance.
const N=36,S=10n**120n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const lo=(a,b)=>iv(fd(a*S,b),cd(a*S,b)),add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),neg=a=>iv(-a[1],-a[0]),sub=(a,b)=>add(a,neg(b));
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
function read(x,u){
 const axes=[prep(u),prep(fv),prep(sv),prep([z,z,lo(24n,145n)])], color=sum(3,k=>mul(u[k],fv[k]));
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
const ga=lo(4n,315n), ge=lo(64n,2835n), gc=lo(27n,1280n), gw=ldiv(sub(one,add(add(sc(ga,6),sc(ge,12)),sc(gc,8))),24);
const sphere=[];
for(let ax=0;ax<3;ax++) for(const sg of [-1,1])sphere.push({w:ga,x:[0,1,2].map(j=>j===ax?cn(sg):z)});
for(let ax=0;ax<3;ax++)for(const a of [-1,1])for(const b of [-1,1]){
 let k=0;sphere.push({w:ge,x:[0,1,2].map(j=>j===ax?z:sc(sqrt(lo(1n,2n)),[a,b][k++]))});
}
for(const a of [-1,1])for(const b of [-1,1])for(const c of [-1,1])sphere.push({w:gc,x:[a,b,c].map(s=>sc(sqrt(lo(1n,3n)),s))});
for(let ax=0;ax<3;ax++)for(const a of [-1,1])for(const b of [-1,1])for(const c of [-1,1])sphere.push({w:gw,x:[a,b,c].map((s,j)=>sc(sqrt(lo(1n,11n)),s*(j===ax?3:1)))});
if(sphere.length!==50||gw[0]<=0n)throw Error("cubature");
const overlap=(a,b)=>{if(a[0]>b[1]||a[1]<b[0])throw Error("nonoverlap "+a+" "+b);};
let cubatureChecks=0;
function df(k){let v=1n;for(let j=k;j>0;j-=2)v*=BigInt(j);return v;}
for(let i=0;i<=10;i++)for(let j=0;i+j<=10;j++)for(let k=0;i+j+k<=10;k++){
 const expected=(i+j+k)%2||i%2||j%2||k%2?z:lo(df(i-1)*df(j-1)*df(k-1),df(i+j+k+1));
 const M=plus(sphere.map(({x:[p,q,r],w})=>mul(w,mul(mul(pow(p,i),pow(q,j)),pow(r,k)))));
 overlap(M,expected);if(M[1]-M[0]>10000n)throw Error("cubature check too wide");cubatureChecks++;
}

const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const RQ=(a,b=1n)=>{const g=gcd(a,b);return[a/g,b/g]};
const ra=([a,b],[c,d])=>RQ(a*d+b*c,b*d);
const rm=([a,b],[c,d])=>RQ(a*c,b*d);
const rpn=(a,n)=>[a[0]**BigInt(n),a[1]**BigInt(n)];
const negq=([a,b])=>[-a,b];
const weights=[RQ(4n,315n),RQ(64n,2835n),RQ(27n,1280n)];
weights.push(rm(ra(RQ(1n),negq(ra(ra(rm(weights[0],RQ(6n)),rm(weights[1],RQ(12n))),rm(weights[2],RQ(8n))))),RQ(1n,24n)));
const sqLists=[[[0n,1n],[1n,1n]],[[0n,1n],[1n,2n]],[[1n,3n],[1n,3n]],[[1n,11n],[9n,11n]]];
let exactCubatureChecks=0;
for(let i=0;i<=5;i++)for(let j=0;i+j<=5;j++)for(let k=0;i+j+k<=5;k++){
 let total=RQ(0n);
 for(let shape=0;shape<4;shape++){
  const [base,exc]=sqLists[shape], multi=[2n,4n,0n,8n][shape];
  if(shape===2){total=ra(total,rm(rm(weights[shape],RQ(8n)),rpn(base,i+j+k)));continue;}
  for(let a=0;a<3;a++){
   const powers=[i,j,k];
   const mon=powers.reduce((v,m,l)=>rm(v,rpn(shape===1?(l===a?base:exc):(l===a?exc:base),m)),RQ(1n));
   total=ra(total,rm(mon,rm(weights[shape],RQ(multi))));
  }
 }
 const ex=RQ(df(2*i-1)*df(2*j-1)*df(2*k-1),df(2*(i+j+k)+1));
 if(total[0]!==ex[0]||total[1]!==ex[1])throw Error("exact Lebedev moment mismatch");exactCubatureChecks++;
}

const abs=a=>a[0]>=0n?a:a[1]<=0n?neg(a):iv(0n,max([a[1],-a[0]]));
function Pn(x,n){let a=one,b=x;if(!n)return a;if(n===1)return b;
 for(let k=1;k<n;k++){const c=ldiv(sub(sc(mul(x,b),2*k+1),sc(a,k)),k+1);a=b;b=c;}return b;
}
const positive=[269543156,519096129,730152006,887062600,978228658].map(c=>{
 let l=lo(BigInt(c)-100n,10n**9n)[0],r=lo(BigInt(c)+100n,10n**9n)[1];
 function sgn(v){const a=Pn(iv(v),11);return a[0]>0n?1:a[1]<0n?-1:0}
 const g=sgn(l), h=sgn(r); if(!g||h!==-g)throw Error("root bracket");
 for(let i=0;i<150;i++){const m=(l+r)/2n,k=sgn(m);if(!k)throw Error("bisection");if(k===g)l=m;else r=m;}
 return iv(l,r);
});
const zs=[...positive.toReversed().map(neg),z,...positive], gauss=zs.map(x=>{
 const u=sub(one,mul(x,x)),g=div(sc(sub(Pn(x,10),mul(x,Pn(x,11))),11),u);
 return div(one,mul(u,mul(g,g)));
});
for(let j=0;j<=21;j++)overlap(plus(zs.map((x,i)=>mul(gauss[i],pow(x,j)))),j%2?z:lo(1n,BigInt(j+1)));
const cs21=Array.from({length:21},(_,j)=>trigSeries(ldiv(sc(pi,2*(j<=10?j:j-21)),21),0));
const ss21=Array.from({length:21},(_,j)=>trigSeries(ldiv(sc(pi,2*(j<=10?j:j-21)),21),1));
function padd(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]??z,b[i]??z));}
const polys=[[one],[z,one]];
for(let k=1;k<10;k++)polys.push(padd([z,...polys[k].map(v=>sc(v,2*k+1))],polys[k-1].map(v=>sc(v,-k))).map(v=>ldiv(v,k+1)));
let tail=lo(1n,3n);
for(let l=0;l<=10;l+=2){
 const c=sc(plus(polys[l].map((v,j)=>ldiv(v,j+2))),2*l+1);
 tail=sub(tail,ldiv(mul(c,c),2*l+1));
}
for(let k=10;k<32;k++)polys.push(padd([z,...polys[k].map(v=>sc(v,2*k+1))],polys[k-1].map(v=>sc(v,-k))).map(v=>ldiv(v,k+1)));
const Omega=Array.from({length:17},zero);
for(const p of sphere)for(const q of sphere){
 const d=sum(3,k=>mul(p.x[k],q.x[k])),w=mul(p.w,q.w);let om0=one,om1=d;
 for(let k=1;k<32;k++){
  const next=ldiv(sub(sc(mul(d,om1),2*k+1),sc(om0,k)),k+1);om0=om1;om1=next;
  if((k+1)%2===0)Omega[(k+1)/2]=add(Omega[(k+1)/2],mul(w,next));
 }
}
let res=lo(1n,3n), weighted=z;
for(let l=0;l<=32;l+=2){
 const c=sc(plus(polys[l].map((v,j)=>ldiv(v,j+2))),2*l+1);
 const power=ldiv(mul(c,c),2*l+1);
 res=sub(res,power);
 if(l>10)weighted=add(weighted,mul(power,Omega[l/2]));
}

const dis=x=>x.map(v=>Number(v)/Number(S));

function logatanh(x){let z=zero(),term=x;for(let k=0;k<136;k++){z=add(z,ldiv(term,2*k+1));term=mul(term,mul(x,x));}return add(sc(z,2),iv(0n,4n));}
const H=sc(add(logatanh(lo(1n,5n)),sc(logatanh(lo(1n,3n)),2)),48);
if(H[0]<=84n*S||H[1]>=87n*S)throw Error("bad Wilson tilt");
const e=[one];for(let k=1;k<=441;k++)e.push(ldiv(mul(e.at(-1),H),k));
const radTail=iv(0n,2n*e[441][1]),ex=div(one,add(plus(e.slice(0,441)),radTail));
const J=[one];for(let n=0;n<255;n++)J.push(ldiv(sc(J.at(-1),2*n+1),2*(n+2)));
const un=Array.from({length:12},(_,i)=>mul(ex,add(plus(e.slice(0,441).flatMap((v,j)=>j%2?[]:[mul(v,J[i+j/2])])),radTail)));
const M=un.map(v=>div(v,un[0]));
const polyEval=(p,x)=>p.reduceRight((z,v)=>add(mul(z,x),v),z);
function linear(M,b){
 M=M.map((r,i)=>[...r,b[i]]);const n=M.length;
 for(let i=0;i<n;i++){if(M[i][i][0]<=0n)throw Error("nonpositive Gaussian Hankel pivot");const ip=div(one,M[i][i]);for(let j=i+1;j<n;j++){const f=mul(M[j][i],ip);for(let k=i+1;k<=n;k++)M[j][k]=sub(M[j][k],mul(f,M[i][k]));}}
 const v=Array.from({length:n},zero);for(let i=n-1;i>=0;i--)v[i]=div(sub(M[i][n],sum(n-i-1,j=>mul(v[i+1+j],M[i][i+1+j]))),M[i][i]);return v;
}
const poly=[...linear(Array.from({length:6},(_,i)=>M.slice(i,i+6)),M.slice(6,12).map(neg)),one];
const roots=[];
const gsign=a=>{const f=polyEval(poly,iv(a));return f[0]>0n?1:f[1]<0n?-1:0;};
let left=0n,leftSign=gsign(left);
for(let n=1;n<=512;n++){
 const q=S*BigInt(n)/512n,g=gsign(q);if(!g)continue;
 if(g!==leftSign){let a=left,b=q;for(let k=0;k<108;k++){const m=(a+b)/2n,g0=gsign(m);if(!g0)break;if(g0===leftSign)a=m;else b=m;}roots.push(iv(a,b));}
 left=q;leftSign=g;
}
if(roots.length!==6||roots.some(r=>r[0]<=0n||r[1]>=S||r[1]-r[0]>S/10n**32n))throw Error("radial root isolation");
const pmul=(a,b)=>Array.from({length:a.length+b.length-1},(_,i)=>plus(a.map((v,j)=>i-j>=0&&i-j<b.length?mul(v,b[i-j]):zero())));
function signedDiv(a,b){return b[0]>0n?div(a,b):b[1]<0n?neg(div(a,neg(b))):(()=>{throw Error("bad signed divisor")})();}
function lagrange(xs,j){let p=[one],den=one;for(let i=0;i<xs.length;i++)if(i!==j){p=pmul(p,[neg(xs[i]),one]);den=mul(den,sub(xs[j],xs[i]));}return p.map(v=>signedDiv(v,den));}
const rw=roots.map((v,i)=>plus(lagrange(roots,i).map((c,j)=>mul(c,M[j]))));
if(rw.some(q=>q[0]<=0n))throw Error("negative Gaussian radial weight");
for(let k=0;k<=11;k++)overlap(plus(rw.map((w,i)=>mul(w,pow(roots[i],k)))),M[k]);
const lamb=Array.from({length:7},(_,i)=>i===6?1n:10n**13n);
const slices=[];
for(const u of roots){
 const x=sqrt(u), R=sqrt(sub(one,u));
 const mean=Array.from({length:7},zero),m2=Array.from({length:7},zero),co=Array.from({length:7},zero);
 for(let j=0;j<11;j++){
  const g=ldiv(gauss[j],21),rad=sqrt(sub(one,mul(zs[j],zs[j])));
  for(let k=0;k<21;k++){
   const n=[zs[j],mul(rad,cs21[k]),mul(rad,ss21[k])],p=read(x,n.map(v=>mul(v,R)));
   for(let r=0;r<7;r++){
    mean[r]=add(mean[r],mul(g,p[r]));
    m2[r]=add(m2[r],mul(g,mul(p[r],p[r])));
    co[r]=add(co[r],mul(g,mul(p[r],n[0])));
   }
  }
 }
 const a=mul(x,R);
 slices.push({mean,m2,g:co.slice(0,6).map(v=>div(sc(v,3),a))});
}
const interp=(xs,ys)=>{
 const p=Array.from({length:xs.length},zero);
 for(let i=0;i<xs.length;i++)lagrange(xs,i).forEach((v,j)=>p[j]=add(p[j],mul(v,ys[i])));
 return p;
};
const gs=Array.from({length:6},(_,k)=>interp(roots.slice(0,5),slices.slice(0,5).map(s=>s.g[k])));
const vp=interp(roots.slice(0,5),slices.slice(0,5).map(s=>s.mean[6]));
for(let k=0;k<6;k++)overlap(polyEval(gs[k],roots[5]),slices[5].g[k]);overlap(polyEval(vp,roots[5]),slices[5].mean[6]);
const ec=Array.from({length:7},(_,j)=>sqrt(plus(slices.map((r,i)=>{
 const fitted=j===6?mul(r.mean[6],r.mean[6]):ldiv(mul(mul(r.g[j],r.g[j]),mul(roots[i],sub(one,roots[i]))),3);
 return mul(rw[i],sub(r.m2[j],fitted));
}))));
const E=plus(ec.map((e,k)=>sc(e,lamb[k])));
const choose=(n,k)=>k===0?1:n*choose(n-1,k-1)/k;
const bern=p=>p.map((_,i)=>plus(p.slice(0,i+1).map((v,j)=>ldiv(sc(v,choose(i,j)),choose(p.length-1,j)))));
const signs=gs.map(v=>{
 const b=bern(v);if(b.every(x=>x[0]>0n))return 1;if(b.every(x=>x[1]<0n))return -1;throw Error("unresolved dipole sign on full radius");
});
if(bern(vp).some(x=>x[0]<=0n))throw Error("unresolved radial vacuum positivity");
const RV=Array.from({length:10},(_,k)=>{
 const j=2*k+2;
 return div(sc(mul(ex,add(plus(e.slice(0,441).flatMap((v,t)=>t%2?[]:[mul(v,lo(2n,BigInt((j+t)*(j+t+2))))])),radTail)),2),mul(pi,un[0]));
});
const out=Array.from({length:7},(_,k)=>plus(slices.map((r,i)=>mul(rw[i],r.mean[k]))));
const refAbs=add(out[6],plus(gs.map((p,j)=>sc(plus(p.map((c,k)=>mul(c,RV[k]))),BigInt(signs[j])*lamb[j]))));
const acap=add(refAbs,iv(-E[1],E[1]));
const P=sc(sub(mul(out[1],out[2]),mul(out[0],out[3])),2);
const D=sc(add(mul(out[4],out[1]),mul(out[5],out[0])),-2);
console.log({roots:roots.map(dis),rw:rw.map(dis),E:dis(E),acap:dis(acap),refAbs:dis(refAbs),out:out.map(dis),P:dis(P),D:dis(D),signs,ec:ec.map(dis),Rv:RV.map(dis),minVacCoeff:bern(vp).map(dis)});

const fp=Array.from({length:7},(_,k)=>interp(roots,slices.map(s=>s.mean[k])));
const sp=Array.from({length:5},(_,k)=>ldiv(plus(gs.map((p,j)=>sc(p[k],BigInt(signs[j])*lamb[j]))),2));
const moment=(p,V)=>plus(p.map((c,k)=>mul(c,V[k])));
const ax=(a,b)=>a.map(q=>mul(q,b));
const lin=(polys,cs)=>polys.reduce((acc,p,j)=>padd(acc,ax(p,cs[j])),[zero()]);
const normR=RV.map(v=>sc(v,2));
const vmin=min(bern(vp).map(v=>v[0]));
function upperQ(q){if(q[1]<0n)throw Error("negative square enclosure");return sqrt(iv(0n,q[1]))[1];}
function radial(z){
 const coeff=lin(fp,z),I=plus(out.map((q,i)=>mul(q,z[i]))),c=div(I,refAbs);
 const g=padd(coeff,ax(vp,neg(c))),h=ax(sp,c);
 const pe=add(sub(moment(pmul(g,g),M),sc(moment(pmul(g,h),normR),2)),moment(pmul([zero(),one,neg(one)],pmul(h,h)),M));
 const pe0=moment(pmul(coeff,coeff),M);
 const sig=div(add(iv(upperQ(pe)),mul(iv(E[1]),iv(max(c.map(x=>x<0n?-x:x))))),sqrt(mul(iv(vmin),acap)));
 const naive=div(iv(upperQ(pe0)),sqrt(mul(iv(vmin),acap)));
 return {directedSD:dis(sig),uncenteredSD:dis(naive),q:dis(pe),c:dis(c)};
}
const bg=[
 [neg(out[3]),out[2],out[1],neg(out[0]),zero(),zero(),zero()],
 [neg(out[5]),neg(out[4]),zero(),zero(),neg(out[1]),neg(out[0]),zero()]
];
const vals=bg.map(v=>radial(ax(v,div(cn(2),acap))));
const sigRows=out.map((_,j)=>radial(out.map((_,i)=>i===j?one:zero())));
const iP=div(P,mul(acap,acap)),iD=div(D,mul(acap,acap));
const resFinal={contractions:vals,rows:sigRows.map(x=>x.directedSD[1]),original:[dis(iP),dis(iD)],vmin:Number(vmin)/Number(S)};
console.log(JSON.stringify(resFinal));
