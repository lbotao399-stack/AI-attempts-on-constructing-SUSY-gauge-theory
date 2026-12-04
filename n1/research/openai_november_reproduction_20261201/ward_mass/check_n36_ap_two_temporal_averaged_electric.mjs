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
const nodes=Array.from({length:N/2+1},(_,i)=>[sub(cn(1),Cs(2*i)),mul(Sn(2*i),Sn(2*i)),i===0||i===N/2?1:2]);
let AB=new Map();for(const n of [0,1,11,12,13])AB.set(n,[cn(0),cn(0),cn(0),cn(0),cn(0)]);
for(let i=0;i<nodes.length;i++)for(let j=i;j<nodes.length;j++)for(let k=j;k<nodes.length;k++){
 const [a,b]=[0,1].map(s=>add(add(nodes[i][s],nodes[j][s]),nodes[k][s]));
 const wt=nodes[i][2]*nodes[j][2]*nodes[k][2]*(i===k?1:i===j||j===k?3:6);
 for(let f=1;f<2*N;f+=2){
 const aa=sub(add(a,sub(cn(1),Cs(f))),lo(1n,2n)); const b0=Sn(f);
 const dd=add(add(mul(aa,aa),mul(b0,b0)),b);
 const X=div(aa,dd),Y=div(b0,dd);
 for(const d of AB.keys()){const z=AB.get(d);z[0]=add(z[0],sc(mul(X,Cs(d*f)),wt));z[1]=add(z[1],sc(mul(Y,Sn(d*f)),wt));z[2]=add(z[2],sc(mul(div(b,dd),Cs(d*f)),wt));z[3]=add(z[3],sc(mul(mul(b,X),Cs(d*f)),wt));z[4]=add(z[4],sc(mul(mul(b,Y),Sn(d*f)),wt));}
 }
}
for(const vals of AB.values()) for(let i=0;i<vals.length;i++)vals[i]=ldiv(vals[i],(i>=2?3:1)*N**4);

function folded(d){
 let eps=1;while(d>N/2){d-=N;eps=-eps;}while(d<-N/2){d+=N;eps=-eps;}
 const [a,b,c]=AB.get(Math.abs(d));return [sc(a,eps),sc(b,eps*sg(d)),sc(c,eps)];
}
const dsp=(d,σ)=>{const [a,b]=folded(d);return add(a,sc(b,σ));};
const cr=d=>folded(d)[2];
function full(hL,hR,σ){
 const [aL,aR,bL,bR]= σ===1?[0,35,12,11]:[35,0,11,12];
 const signR=hR===-1?-1:1;
 if(hR===-1)hR=35;
 return sc(mul(mul(cr(hL-aL),dsp(aR-bL,σ)),cr(bR-hR)),18*signR);
}
const N3=BigInt(N)**3n;
for(const [L,R] of [[11,0],[12,0],[11,-1],[12,-1]]){
 for(const σ of [1,-1]){
 const v=full(L,R,σ),n=ldiv(v,N3);
 console.log(L,R,σ,v.map(String),v.map(x=>Number(x)/Number(S)),n.map(x=>Number(x)/Number(S)));
 }
}
for(const d of [11,12,13,23,-23]){const v=cr(d);console.log(d,'C',v.map(String),v.map(x=>Number(x)/Number(S)));}
for(const [d,σ] of [[23,1],[-11,-1]]){const v=dsp(d,σ);console.log(d,'d',σ,v.map(String),v.map(x=>Number(x)/Number(S)));}

for(const [L,R] of [[11,0],[12,0],[11,-1],[12,-1]]){
 const p=full(L,R,1),m=full(L,R,-1);
 if(!(p[0]>0n&&m[1]<0n&&p[0]>S/10n**19n&&m[1]<-S/10n**19n))throw Error("signed benchmark enclosure");
}
const ca=(a,b)=>[a[0]+b[0],a[1]+b[1]],cm=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],cc=a=>[a[0],-a[1]],csign=(a,s)=>[a[0]*s,a[1]*s];
const ci=(a)=>[a,0], iunit=[0,1],z0=ci(0),one=ci(1);
const mx=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>f(i,j)));
const ct=A=>mx(A[0].length,A.length,(i,j)=>cc(A[j][i])),mm=(A,B)=>mx(A.length,B[0].length,(i,j)=>A[0].reduce((z,v,k)=>ca(z,cm(A[i][k],B[k][j])),z0)),madd=(A,B)=>mx(A.length,A[0].length,(i,j)=>ca(A[i][j],B[i][j])),ms=(A,s)=>A.map(r=>r.map(e=>csign(e,s))),same=(A,B)=>JSON.stringify(A)===JSON.stringify(B);
const Id=mx(4,4,(i,j)=>ci(i===j?1:0)),Z=ms(Id,0);
const σp=[[[z0,one],[one,z0]],[[z0,csign(iunit,-1)],[iunit,z0]],[[one,z0],[z0,ci(-1)]]];
const gg=[mx(4,4,(i,j)=>ci(Math.abs(i-j)===2?1:0))];
for(const p of σp)gg.push(mx(4,4,(i,j)=>(i>>1)===(j>>1)?z0:cm(csign(iunit,i<2?1:-1),p[i%2][j%2])));
let nn=0;
for(let i=0;i<4;i++)for(let j=0;j<4;j++){
 if(!same(ct(gg[i]),gg[i])||!same(madd(mm(gg[i],gg[j]),mm(gg[j],gg[i])),i===j?ms(Id,2):Z))throw Error("gamma frame");
 nn++;
}
for(let i=1;i<4;i++){
 const Γ=mm(gg[0],gg[i]);
 if(!same(mm(Γ,gg[i]),gg[0])||!same(mm(gg[i],ct(Γ)),gg[0]))throw Error("electric slot spin identity");
 nn+=2;
}
const A=[[0,0,0],[0,0,-1],[0,1,0]].map(r=>r.map(ci)),B=[[0,0,1],[0,0,0],[-1,0,0]].map(r=>r.map(ci));
if(!same([mm(A,B)[1][0],mm(B,A)[1][0]],[one,z0]))throw Error("ordered color bridge");
nn+=2;
console.log(nn+" exact Clifford and color bridge identities; all eight AP interval signs and margins passed");


function weighted(d){
 let eps=1;while(d>N/2){d-=N;eps=-eps;}while(d<-N/2){d+=N;eps=-eps;}
 const [, , ,a,b]=AB.get(Math.abs(d));return [sc(a,eps),sc(b,eps*sg(d))];
}
function bareElectric(d,σ){
 const [a,b]=weighted(d);return ldiv(sc(sub(a,sc(b,σ)),3),2);
}
const vac=sc(add(mul(dsp(11,1),dsp(23,1)),mul(dsp(-23,-1),dsp(-11,-1))),-8);
for(const [L,R] of [[11,0],[12,0],[11,-1],[12,-1]])for(const sig of [1,-1]){
 const g=bareElectric(L-R,sig),open=ldiv(sc(full(L,R,sig),2),3),closed=ldiv(mul(vac,g),3),fullAvg=add(open,closed);
 if(sig>0?fullAvg[0]<=7n*S/10n**19n:fullAvg[1]>=-7n*S/10n**19n)throw Error("expected physical signed angular margins");
 console.log(L,R,sig, [g,open,closed,fullAvg].map(v=>v.map(x=>Number(x)/Number(S))),fullAvg.map(String));
}
console.log("vac mix",vac.map(String));

const eps=lo(1n,10n**24n),ratioBound=mul(cn(2n**77n),mul(eps,eps)); // 8 M 128^6 eps^2
if(ratioBound[1]>=7n*S/10n**19n)throw Error("Cauchy remainder fails retained margin");
