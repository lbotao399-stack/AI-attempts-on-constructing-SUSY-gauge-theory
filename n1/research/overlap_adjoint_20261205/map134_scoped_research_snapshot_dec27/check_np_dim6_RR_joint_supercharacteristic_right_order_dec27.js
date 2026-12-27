// Exact joint super Gaussian auxiliary checker mod1009, right ordered external slots.
const P=1009,N=10,SZ=(N+1)*16,mod=x=>((x%P)+P)%P;
const pow=(x,n)=>{let a=mod(x),b=1;while(n){if(n&1)b=mod(b*a);a=mod(a*a);n>>=1;}return b;};
const inv=x=>{if(!mod(x))throw Error("zero");return pow(x,P-2);},rat=(a,b)=>mod(a*inv(b));
const Z=()=>Array(SZ).fill(0),ix=(j,b)=>16*j+b,mono=(j,b,c=1)=>{let A=Z();A[ix(j,b)]=mod(c);return A;},add=(A,B,k=1)=>A.map((x,i)=>mod(x+k*B[i]));
const sign=(a,b)=>{let d=0;for(let i=0;i<4;i++)if(a>>i&1)for(let j=0;j<i;j++)if(b>>j&1)d^=1;return d?-1:1;};
function mul(A,B){let C=Z();for(let i=0;i<SZ;i++)if(A[i])for(let j=0;j<SZ;j++)if(B[j]){let a=i%16,b=j%16,n=(i>>4)+(j>>4);if(n>N||(a&b))continue;let k=ix(n,a|b);C[k]=mod(C[k]+sign(a,b)*A[i]*B[j]);}return C;}
function exp(Q){let A=mono(0,0),T=A.slice();for(let j=1;j<=N+5;j++){T=mul(T,Q).map(x=>mod(x*inv(j)));A=add(A,T);}return A;}
function DJ(A){let B=Z();for(let j=1;j<=N;j++)for(let b=0;b<16;b++)B[ix(j-1,b)]=mod(j*A[ix(j,b)]);return B;}
function X(A,k,adj=false){let B=Z(),r=1<<(k+2);for(let j=0;j<=N;j++)for(let b=0;b<16;b++)if(A[ix(j,b)]){if(adj){if(!(b&r))B[ix(j,b|r)]=mod(sign(b,r)*A[ix(j,b)]);}else if(b&r)B[ix(j,b^r)]=mod(sign(b^r,r)*A[ix(j,b)]);}return B;}
function subst(A,js,es){let B=Z();for(let j=0;j<=N;j++)for(let b=0;b<16;b++)if(A[ix(j,b)]){let C=mono(0,b&3,A[ix(j,b)]);for(let k=0;k<j;k++)C=mul(C,js);for(let k=0;k<2;k++)if(b>>(k+2)&1)C=mul(C,es[k]);B=add(B,C);}return B;}
function regs(k){return [DJ,F=>add(X(F,0),X(F,1,true),k),F=>add(X(F,1),X(F,0,true),-k)];}
const equal=(A,B,max=4)=>A.slice(0,16*(max+1)).every((v,i)=>v===B[i]);
function solve(cols,b){let m=cols.length,rows=[];for(let i=0;i<16*5;i++){let r=cols.map(c=>c[i]);if(r.some(Boolean)||b[i])rows.push(r.concat(b[i]));}
 let lead=0,sel=[];for(let j=0;j<m;j++){let k=rows.findIndex((r,i)=>i>=lead&&r[j]);if(k<0)throw Error("rank");[rows[lead],rows[k]]=[rows[k],rows[lead]];let z=inv(rows[lead][j]);rows[lead]=rows[lead].map(v=>mod(v*z));for(let i=0;i<rows.length;i++)if(i!==lead){let a=rows[i][j];rows[i]=rows[i].map((v,k)=>mod(v-a*rows[lead][k]));}sel[j]=lead++;}
 for(let r of rows.slice(lead))if(r[m])throw Error("inconsistent");
 return sel.map(i=>rows[i][m]);}
let ct=0;
for(const [a,c,b0,b1,q,s,f,g,kr] of [[3,5,2,7,2,3,4,5,3],[7,0,3,1,3,1,2,4,0],[2,1,5,6,4,2,1,3,7]]){
 let Q=add(add(add(mono(2,0,rat(a,2)),mono(0,12,c)),mono(1,5,b0)),mono(1,10,b1));
 let Phi=exp(Q),js=add(add(mono(1,0,q),mono(0,5,f)),mono(0,10,g)),es=[mono(0,4,s),mono(0,8,s)],G=subst(Phi,js,es),LF=regs(kr),LC=regs(kr+1);
 let VE=[];
 for(let i=0;i<3;i++){let slots=[];for(let j=0;j<3;j++)for(let th=0;th<4;th++){let parity=((th&1)+((th>>1)&1))%2;if(parity===((i>0)^(j>0)))slots.push([j,th]);}
 let cols=slots.map(([j,th])=>mul(LC[j](G),mono(0,th))),target=subst(LF[i](Phi),js,es),v=solve(cols,target);
 let eff=F=>{let R=Z();for(let k=0;k<v.length;k++){let [j,th]=slots[k];R=add(R,mul(LC[j](F),mono(0,th)),v[k]);}return R;};
 if(!equal(eff(G),target))throw Error("linear mismatch");VE.push(eff);ct++;}
 for(let i=0;i<3;i++)for(let j=0;j<3;j++){
 let direct=subst(LF[i](LF[j](Phi)),js,es),coarse=VE[i](VE[j](G)),diff=add(direct,coarse,-1),scalar=Z();
 for(let th=0;th<4;th++)scalar[ix(0,th)]=diff[ix(0,th)];
 if(!equal(diff,mul(G,scalar)))throw Error("pair mismatch "+i+" "+j+" config "+a);
 ct++;}
}
console.log("PASS",ct,"super-characteristic ordered linear/pair comparisons");
