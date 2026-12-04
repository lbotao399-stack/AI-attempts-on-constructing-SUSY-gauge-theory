const N=36,S=10n**48n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const lo=(a,b)=>iv(fd(a*S,b),cd(a*S,b)),add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),neg=a=>iv(-a[1],-a[0]),sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let c=a.flatMap(x=>b.map(y=>x*y));return iv(fd(min(c),S),cd(max(c),S))};
const sc=(a,k)=>{k=BigInt(k);return k>=0n?iv(k*a[0],k*a[1]):iv(k*a[1],k*a[0])};
const ldiv=(a,k)=>iv(fd(a[0],BigInt(k)),cd(a[1],BigInt(k)));
const div=(a,b)=>{if(b[0]<=0n)throw Error('nonpositive physical Fourier denominator');let q=a.flatMap(x=>b.map(y=>lo(x,y)));return iv(min(q.map(x=>x[0])),max(q.map(x=>x[1])))};
function atan(q){let a=cn(0);for(let j=0;j<45;j++)a=add(a,lo((-1n)**BigInt(j),(2n*BigInt(j)+1n)*(BigInt(q)**BigInt(2*j+1))));return add(a,unit)}
const pi=sub(sc(atan(5),16),sc(atan(239),4));
function trigSeries(x,odd){let sum=odd?x:cn(1),u=sum,square=neg(mul(x,x));for(let k=1;k<=45;k++){let a=2*k+odd;u=ldiv(mul(u,square),a*(a-1));sum=add(sum,u)}return add(sum,unit)}
const sg=k=>k<0?-1:1;
function trig(n,odd){n=((n%(2*N))+2*N)%(2*N);let s=1;if(n>N){n=2*N-n;if(odd)s=-s;}if(n>N/2){n=N-n;if(!odd)s=-s;}return sc(trigSeries(ldiv(sc(pi,n),N),odd),s)}
const cs=Array.from({length:2*N},(_,i)=>trig(i,0)),sn=Array.from({length:2*N},(_,i)=>trig(i,1));
const Cs=k=>cs[((k%(2*N))+2*N)%(2*N)],Sn=k=>sn[((k%(2*N))+2*N)%(2*N)];

const nodes=Array.from({length:19},(_,i)=>({
 w:sub(cn(1),Cs(2*i)),sin:Sn(2*i),cos:Cs(2*i),wt:i===0||i===18?1:2,ix:2*i
}));
const make=()=>Array.from({length:5},()=>Array.from({length:5},()=>cn(0)));
const raw=new Map([11,12,13,14].map(d=>[d,make()]));
// table rows indexed by spatial displacement r; entries sum [A_r,B_r,C_r,C_r^trans].
let bbMap=new Map([11,12,13].map(t=>[t,[cn(0),cn(0)]]));
for(let i=0;i<19;i++)for(let j=i;j<19;j++)for(let k=j;k<19;k++){
 const T=[nodes[i],nodes[j],nodes[k]], sq=T.map(o=>mul(o.sin,o.sin)), bsq=sq.reduce(add,cn(0)), a=T.map(t=>t.w).reduce(add,cn(0));
 const cos=Array.from({length:5},(_,r)=>T.map(o=>Cs(r*o.ix)));
 const ca=cos.map(a=>a.reduce(add,cn(0))), sa=cos.map((u,r)=>T.map(o=>mul(o.sin,Sn(r*o.ix))).reduce(add,cn(0)));
 const ta=cos.map(u=>u.map((z,i)=>mul(z,sub(bsq,sq[i]))).reduce(add,cn(0)));
 const ww=T.map((o,i)=>sc(mul(add(cn(1),o.cos),sub(bsq,sq[i])),2)).reduce(add,cn(0));
 const wt=T.reduce((z,t)=>z*t.wt,1)*(i===k?1:i===j||j===k?3:6);
 for(let f=1;f<72;f+=2){
 const aa=sub(add(a,sub(cn(1),Cs(f))),lo(1n,2n)), b0=Sn(f), dd=add(add(mul(aa,aa),mul(b0,b0)),bsq);
 const inv=div(cn(1),dd), x=mul(aa,inv), y=mul(b0,inv);
 for(const [d,rows] of raw){
 const ca0=mul(x,Cs(f*d)),sb0=mul(y,Sn(f*d)),ic0=mul(inv,Cs(f*d));
 for(let rr=0;rr<=4;rr++){
 const a=rows[rr];
 a[0]=add(a[0],sc(mul(ca0,ca[rr]),wt));a[1]=add(a[1],sc(mul(sb0,ca[rr]),wt));a[2]=add(a[2],sc(mul(ic0,sa[rr]),wt));a[3]=add(a[3],sc(mul(ic0,ta[rr]),wt));
 }
 if(bbMap.has(d)){const z=bbMap.get(d);z[0]=add(z[0],sc(mul(ca0,ww),wt));z[1]=add(z[1],sc(mul(sb0,ww),wt));}
 }
 }
}
for(const V of raw.values())for(const a of V) for(let i=0;i<4;i++)a[i]=ldiv(a[i],(i===3?6:3)*36**4);
for(const z of bbMap.values()){z[0]=ldiv(z[0],6*36**4);z[1]=ldiv(z[1],6*36**4);}
function off(d,r){
 let s=1;while(d>18){d-=36;s=-s}while(d<-18){d+=36;s=-s}
 const [a,b,c,t]=raw.get(Math.abs(d))[Math.abs(r)];
 return [sc(a,s),sc(b,s*sg(d)),sc(c,s*sg(r)),sc(t,s)];
}
const pa=[[cn(0),cn(1)],[cn(1),cn(0)]], pb=[[cn(1),cn(0)],[cn(0),cn(-1)]], Id=[[cn(1),cn(0)],[cn(0),cn(1)]];
const m=(X,Y)=>X.map((r,i)=>Y[0].map((z,j)=>add(mul(r[0],Y[0][j]),mul(r[1],Y[1][j])))), p=(X,Y)=>X.map((r,i)=>r.map((v,j)=>add(v,Y[i][j]))), sm=(X,a)=>X.map(r=>r.map(v=>mul(v,a))), tr=X=>add(X[0][0],X[1][1]), fold=(A,s)=>sm(p(Id,sm(A,cn(s))),lo(1n,2n));
const tC=(d,l)=>off(d,l)[3];
const lm=(d,l)=>sm(pb,sc(add(tC(d,l),tC(d,l+1)),4));
const rm=(d,l)=>{
 const pr=off(d,l-1),pu=off(d,l+1), da=sub(pr[0],pu[0]),db=sub(pr[1],pu[1]),dc=sub(pr[2],pu[2]);
 return p(p(sm(pa,sub(dc,sc(tC(d,l),4))),sm(pb,neg(db))),sm(m(pa,pb),neg(da)));
};
const prop=(d,l)=>{const [a,b,c]=off(d,l);return p(p(sm(Id,a),sm(pa,b)),sm(pb,c));};
function eb(h,l){
 let sum=sm(Id,cn(0));
 for(const [ar,ac,as] of [[0,35,1],[35,0,-1]])for(const [dr,dc,ds] of [[l+1,l,1],[l,l+1,-1]]){
  const prod=[lm(h-ar,l),fold(pa,as),prop(ac-h,-dr),fold(pb,ds),rm(h,dc)].reduce(m);
  sum=p(sum,sm(prod,lo(-BigInt(as*ds),4n))); // -1/4 from seam sign and leaves
 }
 return [1,-1].map(s=>sc(tr(m(fold(pa,s),sum)),2)); // four-spin multiplicity 2
}

for(const h of [11,13]){
 const [ba,bb]=bbMap.get(h), plus=add(ba,bb), minus=sub(ba,bb);
 if(!(plus[0]>0n&&minus[1]<0n))throw Error("BB signs");
 for(const [i,v] of [plus,minus].entries())console.log("BB",h,i,v.map(String),v.map(x=>Number(x)/Number(S)));
 for(const [i,v] of eb(h,2).entries()){
 if(!(v[1]<-S/10n**21n))throw Error("EB sign/margin");
 console.log("EB",h,i,v.map(String),v.map(x=>Number(x)/Number(S)));
 }
}

const [bb0,bb1]=bbMap.get(12), scaleOld=ldiv(mul(lo(40n,401n),lo(40n,401n)),36**3);
const arch = [ [1321407275718826297725852840n,1321407275718826297725852841n],[-2253992197226514014249994602n,-2253992197226514014249994601n] ];
for(const [k,sgn] of [1,-1].entries()){
 const val=mul(add(bb0,sc(bb1,sgn)),scaleOld), ov=arch[k].map(x=>x*10n**8n);
 if(val[1]<ov[0]||val[0]>ov[1])throw Error("N36 archived h=12 magnetic check");
 console.log("oldBB12",sgn,val.map(String));
}

