// Exact native Cartan low-centroid replay: Clifford words and cell aliases.
// Algebra over F_1019[i] with i^2=-1; F_1019 is 3 mod 4.
const P=1019, md=x=>((x%P)+P)%P;
const Z=[0,0],one=[1,0],ii=[0,1], zz=([a,b],[c,d])=>[md(a+c),md(b+d)],pm=([a,b],[c,d])=>[md(a*c-b*d),md(a*d+b*c)];
const cj=([a,b])=>[a,md(-b)], neg=([a,b])=>[md(-a),md(-b)];
const pow=(a,n,p)=>{let r=1;while(n){if(n&1)r=r*a%p;a=a*a%p;n>>=1;}return r;};
const inv=a=>{if(!md(a))throw Error("zero inverse");return pow(md(a),P-2,P);};
const sp=()=>Array.from({length:16},()=>Z);
const blade=(mask,v=one)=>{const a=sp();a[mask]=v;return a;};
const I=blade(0), G=blade(15), gin=(vectors)=>{const a=sp();vectors.forEach((c,i)=>a[1<<i]=c);return a;};
const dot=(a,b)=>md(a.reduce((v,t,k)=>v+t*b[k],0));
const sign=(i,j)=>{let r=0;for(let a=0;a<4;a++)if(i&(1<<a))for(let b=0;b<a;b++)if(j&(1<<b))r++;return r&1;};
const mul=(a,b)=>{const v=sp();for(let i=0;i<16;i++)if(a[i][0]||a[i][1])for(let j=0;j<16;j++)if(b[j][0]||b[j][1]){
 let x=pm(a[i],b[j]);if(sign(i,j))x=neg(x);v[i^j]=zz(v[i^j],x);
 }return v;};
const add=(a,b)=>a.map((x,i)=>zz(x,b[i]));
const sc=(a,c)=>a.map(x=>pm(x,c));
const dag=a=>a.map((x,i)=>sign(i,i)?neg(cj(x)):cj(x));
let checks=0, returns=0;
function eq(a,b){for(let i=0;i<a.length;i++){if(a[i][0]!==b[i][0]||a[i][1]!==b[i][1])throw Error("Clifford return");checks++;}}
const det3=(a,b,c)=>md(a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]));
for(let t=1;t<=240;t++){
 const row=j=>Array.from({length:4},(_,i)=>md(t*(17+7*j*i)+t*t*(i+j+3)+13*i*i*(j+1)+11*j*j+(i+1)**(j+1)));
 const w=row(1), den=md(1+dot(w,w));if(!den)continue;
 const a=row(2), b=row(3), s=w.map(x=>md(2*x*inv(den)));
 const v=Array.from({length:4},(_,i)=>{const omit=x=>x.filter((_,j)=>j!==i);return md((i%2?-1:1)*det3(omit(s),omit(a),omit(b)));});
 const nv=dot(v,v);if(!nv)continue;
 if(dot(v,s)||dot(v,a)||dot(v,b))throw Error("cofactor");
 const V=add(blade(0,[md((1-dot(w,w))*inv(den)),0]),gin(s.map(x=>[0,x])));
 const Y=add(blade(0,[t,md(t*t)]),gin(a.map((x,j)=>[x,b[j]])));
 const H0=mul(G,sc(add(I,V),[inv(2),0]));
 const D1=sc(add(Y,mul(V,mul(mul(G,Y),G))),[inv(4),0]);
 const H1=add(mul(G,D1),sc(G,[md(t*17),md(t*19)])); // genuine scalar contact with arbitrary Fourier tile
 const S=sc(mul(G,gin(v.map(x=>[x,0]))),ii);
 const Sconj=A=>sc(mul(mul(S,A),S),[inv(nv),0]);
 eq(mul(S,S),sc(I,[nv,0]));eq(Sconj(Y),Y);eq(Sconj(V),V);eq(Sconj(G),sc(G,[-1,0]));
 eq(Sconj(H0),sc(H0,[-1,0]));eq(Sconj(H1),sc(H1,[-1,0]));
 const d2=mul(H0,H0)[0][0], aa=md(t+3);
 const ee=md(aa*aa-d2);if(!ee)continue;
 const R=(sgn)=>sc(add(I,sc(G,[sgn,0])),[inv(2),0]);
 const resolv=(sgn)=>sc(add(sc(I,[sgn*aa,0]),H0),[inv(ee),0]);
 const ret=(sgn)=>mul(mul(mul(mul(R(sgn),dag(H1)),resolv(sgn)),H1),R(sgn));
 const sp1=ret(1),sp2=ret(-1);eq(Sconj(sp1),sc(sp2,[-1,0]));eq([zz(sp1[0],sp2[0])],[Z]);
 // Terms of the direct second-order return are Clifford words in V, Y and their adjoints.
 const direct=mul(V,mul(dag(Y),mul(V,Y)));eq([mul(G,direct)[0]],[Z]);
 returns++;
}
for(const [b,p] of [[3,109],[9,109],[27,109],[81,163]]){
 const z=Array.from({length:p-1},(_,j)=>j+1).find(x=>pow(x,b,p)===1&&pow(x,b/3,p)!==1);
 if(!z)throw Error("missing primitive root");
 for(let k=0;k<b;k++){
  let s=0;for(let j=0;j<b;j++)s=(s+pow(z,j*k,p))%p;
  if(s!==(k===0?b:0))throw Error("cell alias");checks++;
 }
}
for(let t=0;t<160;t++){
 const b=Array.from({length:6},(_,j)=>md((t+1)**2*(j+3)+(j+1)**3+17*t*j)), masks=[3,5,9,6,10,12];
 const M=b.reduce((u,z,j)=>add(u,blade(masks[j],[0,z])),sc(I,[t,0]));
 const pf=md(b[0]*b[5]-b[1]*b[4]+b[2]*b[3]);
 eq([sc(mul(G,mul(M,M)),[4,0])[0]],[[md(-8*pf),0]]);
}

// Explicit Euclidean spin-antiunitary and single-chirality Hermitian tests.
const mat=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)));
const mm=(a,b)=>mat(a.length,(i,j)=>a[i].reduce((s,v,k)=>zz(s,pm(v,b[k][j])),Z));
const mneg=a=>a.map(r=>r.map(neg)),mcj=a=>a.map(r=>r.map(cj));
const meq=(a,b)=>eq(a.flat(),b.flat());
const J2=[[Z,one],[neg(one),Z]], J4=mat(4,(i,j)=>(i>>1)===(j>>1)?J2[i&1][j&1]:Z);
const I4=mat(4,(i,j)=>i===j?one:Z);
const Is=[[one,Z],[Z,one]],pauli=[[[Z,one],[one,Z]],[[Z,neg(ii)],[ii,Z]],[[one,Z],[Z,neg(one)]]];
const gam=[mat(4,(i,j)=>(i>>1)!==(j>>1)?Is[i&1][j&1]:Z),
 ...pauli.map(A=>mat(4,(i,j)=>(i>>1)!==(j>>1)?pm((i>>1)?neg(ii):ii,A[i&1][j&1]):Z))];
meq(mm(J4,mcj(J4)),mneg(I4));
for(const g of gam)meq(mm(mm(J4,mcj(g)),mneg(J4)),g);
const ga5=gam.reduce(mm);meq(mm(mm(J4,mcj(ga5)),mneg(J4)),ga5);
for(let t=0;t<120;t++){
 const A=[[[md(t*t+2),0],[md(t*10),md(t*t+1)]],[[md(t*10),md(-t*t-1)],[md(t*t*t+2),0]]];
 const JA=mm(mm(J2,mcj(A)),mneg(J2));
 const ev=mat(2,(i,j)=>pm(zz(A[i][j],JA[i][j]),[inv(2),0]));
 const od=mat(2,(i,j)=>pm(zz(A[i][j],neg(JA[i][j])),[inv(2),0]));
 const avg=pm(zz(A[0][0],A[1][1]),[inv(2),0]);meq(ev,mat(2,(i,j)=>i===j?avg:Z));
 eq([zz(od[0][0],od[1][1])],[Z]);
}
console.log(`${checks} exact low-centroid and cell alias checks; ${returns} full Clifford returns.`);
