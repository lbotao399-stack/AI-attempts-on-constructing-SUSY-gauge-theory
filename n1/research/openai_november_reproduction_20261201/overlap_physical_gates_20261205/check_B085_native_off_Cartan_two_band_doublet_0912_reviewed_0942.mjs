// Exact modular Clifford and integer AP/terminal checks for the two-band chart.
const p=1009,m=x=>(x%p+p)%p;
const pow=(x,n)=>n?m(pow(m(x*x),Math.floor(n/2))*(n%2?x:1)):1;
const I=Array.from({length:p},(_,x)=>x).find(x=>m(x*x+1)===0);
const inv=x=>pow(m(x),p-2),s=()=>Array(16).fill(0);
const E=i=>{let a=s();a[1<<i]=1;return a},one=s();one[0]=1;
const add=(a,b)=>a.map((x,i)=>m(x+b[i])),sc=(a,k)=>a.map(x=>m(x*k));
const bits=i=>i?1+bits(i&(i-1)):0;
const dag=a=>a.map((x,i)=>m(x*((bits(i)*(bits(i)-1)/2)%2?-1:1)));
const pr=(a,b)=>{const o=s();for(let i=0;i<16;i++)for(let j=0;j<16;j++){let n=0;for(let k=0;k<4;k++)if(i>>k&1)n+=bits(j&((1<<k)-1));o[i^j]=m(o[i^j]+(n%2?-1:1)*a[i]*b[j]);}return o};
const vec=g=>g.reduce((a,x,i)=>add(a,sc(E(i),x)),s());
const biv=a=>a.map((x,i)=>bits(i)===2?x:0);
let count=0;function ck(x){if(!x)throw Error('native two-band test');count++;}
function eq(a,b){a.forEach((x,i)=>ck(x===b[i]));}
function conj(a){return a.map((x,i)=>i===0?x:-x);}
for(let f=1;f<=200;f++){
 const v=[f+3,5*f+7,7*f+9,11*f+10],r=m(v.reduce((a,b)=>m(a+b*b),0)),den=m(r+1);if(!den)continue;
 const w=m((1-r)*inv(den)),g=v.map(x=>m(2*x*inv(den))),G=vec(g);
 const uv=[f+13,3*f+17].map(x=>{const d=m(1+x*x);return d?[m(2*x*inv(d)),m((1-x*x)*inv(d))]:null});if(uv.some(x=>!x))continue;
 const [[a,b],[c,d]]=uv; const k=m(1+w),h=m(1-w);
 const O1=add(sc(E(1),h*b),sc(G,a)),O2=add(sc(E(2),h*d),sc(G,c));
 const E1=add(sc(one,k*a),sc(pr(G,E(1)),b)),E2=add(sc(one,k*c),sc(pr(G,E(2)),d));
 const got=add(pr(dag(E1),E2),pr(O1,O2));
 const want=add(add(sc(biv(pr(E(1),E(2))),2*h*b*d),sc(biv(pr(G,E(2))),2*a*d)),sc(biv(pr(E(1),G)),2*b*c));
 eq(biv(got),want);ck(got[15]===0);
 // Actual polar tile against scalar and slash with the gamma-Hermitian adjoint convention.
 const V=add(sc(one,w),sc(G,I));
 const Y=add(sc(one,-I*a),sc(E(1),b)),GYG=add(sc(one,-I*a),sc(E(1),-b));
 eq(add(Y,pr(V,GYG)),add(O1,sc(E1,-I)));
 // For a real scalar+bivector the chirality norm difference is twice the Pfaffian wedge.
 const z=[f+1,2*f+3,3*f+5,5*f+7,7*f+11,13*f+17],F=s();
 [3,5,9,6,10,12].forEach((k,i)=>F[k]=m(z[i]));
 const Q=add(sc(one,f),F),W=pr(dag(Q),Q);
 ck(W[15]===m(-2*(z[0]*z[5]-z[1]*z[4]+z[2]*z[3])));
}
for(const b of [9,27,81,243])for(const nb of [1,3,5]){
 const n=b*nb,q=2*Math.round(b/4);
 let w=Math.round((b/2-1)/2)*2+1;
 const norm=x=>(x%(2*b)+2*b)%(2*b),key=x=>x.map(norm).join(',');
 const A=[w,0,q,q],B=[b,q,0,q];
 const set=i=>new Set([A,B].flatMap(v=>[-1,1].flatMap(z=>Array.from({length:b},(_,j)=>{
 let u=v.map(x=>z*x);u[i]=2*j;ck(u[3]%b!==0);ck(Math.abs(u[0])%2===1);return key(u);
 }))));
 const L=set(1),R=set(2),T=[...L].filter(x=>R.has(x));
 const expected=[A,B].flatMap(v=>[-1,1].map(z=>key(v.map(x=>x*z))));
 ck(T.length===4&&expected.every(x=>T.includes(x)));
 const xx=[0,1,b-1,b,b+1,n-1];for(const x of xx)for(const v of [A,B])ck(norm(v[0]*(x+b)-v[0]*x)===b);
}
// Exact endpoint constants for the actual canonical neutral-contact isolation argument.
ck(4n*(16n*195n-4n*35n)>35n*195n); // 16/35 - 4/195 > 1/4.
for(const b of [9,27,81,243,729])for(let k=1;k<=b;k+=2){
 ck((k*b)%(2*b)===b);
 if(k>=3)ck(BigInt(9*k*k-16)*36n>=260n*BigInt(k*k)); // 9k²/4-4 >=65k²/36, after multiplying by 144.
}
for(let f=1;f<=127;f++){
 const a=m(f+37),u=m(9*f+11),v=m(13*f+17),G=vec([v,0,0,0]),gamma=s();gamma[15]=1;
 const Da=add(sc(one,u),sc(G,I)),Db=add(sc(one,u),sc(G,-I));
 const H=pr(gamma,Da),Hr=pr(gamma,Db),d=m(u*u+v*v);
 eq(pr(H,H),sc(one,d));eq(pr(Hr,Hr),sc(one,d));
 const left=pr(add(H,sc(one,a)),gamma),right=pr(add(Hr,sc(one,a)),gamma);
 eq(add(left,right),sc(add(sc(one,u),sc(gamma,a)),2));
}
console.log(count+" exact AP/terminal, polarization, Pfaffian and actual isolation identities.");
