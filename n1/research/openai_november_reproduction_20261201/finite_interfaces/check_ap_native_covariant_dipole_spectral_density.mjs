let n=0,P=65537n;const f=x=>(x%P+P)%P, inv=x=>{let b=P-2n,z=1n;x=f(x);if(!x)throw Error("singular");while(b){if(b%2n)z=f(z*x);x=f(x*x);b/=2n;}return z;};
const I=[[1n,0n],[0n,1n]],add=(A,B)=>A.map((r,i)=>r.map((x,j)=>f(x+B[i][j]))),neg=A=>A.map(r=>r.map(x=>f(-x))),m=(A,B)=>A.map(r=>B[0].map((_,j)=>f(r.reduce((z,x,i)=>z+x*B[i][j],0n))));
const ai=A=>{const a=inv(f(A[0][0]*A[1][1]-A[0][1]*A[1][0]));return [[A[1][1],-A[0][1]],[-A[1][0],A[0][0]]].map(r=>r.map(x=>f(x*a)));};
const eq=(x,y)=>{if(x!==y)throw Error("assertion");n++;};
for(let i=1n;i<24n;i++)for(let j=1n;j<24n;j++){
 let A=[[i+2n,1n],[2n,j+4n]],V=[[j+2n,i],[3n,i+1n]],B=add(A,V);
 let det=f(B[0][0]*B[1][1]-B[0][1]*B[1][0]);if(!det)continue;
 let X=ai(A),Y=ai(B),X2=m(X,X),Y2=m(Y,Y),X3=m(X2,X),Y3=m(Y2,Y);
 const l=add(Y3,neg(X3)),r=neg(add(add(m(m(Y3,V),X),m(m(Y2,V),X2)),m(m(Y,V),X3)));
 for(let u=0;u<2;u++)for(let v=0;v<2;v++)eq(l[u][v],r[u][v]);
}
for(let r=1n;r<=40n;r++)for(let a=-r;a<=r;a++)eq((a*a+r*r)**3n<=8n*r**6n,true);
for(let N of [12,24,36,48,72])for(let m=1;m<=N/2;m++){
 let ball=(2*m+1)**3;eq(ball<=27*m**3,true);
 // dyadic shell factor: |k|²/(r+|k|)^6 bounded by s^-4 for r<=s and |k| in [s,2s].
 for(let s=m;s<N;s*=2)for(let k=s;k<=2*s;k++)eq(BigInt(k)**2n*BigInt(s)**4n<=BigInt(k+m)**6n,true);
}
console.log(n+" exact native dipole identities");